"""Jointly retime shared tile values and their consumers with capture-aware routing."""
from collections import Counter, defaultdict
from itertools import product
import argparse
import random
import time
from probe import *

from search import SSAOp, SSAProgram, canonicalize_ssa, parse_ir_to_ssa, verify_and_score_ir

def plans(program, rng, radius, attempts):
    ops = program.ops
    users = defaultdict(list)
    owners = dict(enumerate(range(32)))
    for op in ops:
        for src in op.srcs:
            users[src].append(op.dest)
        if op.code == 'copy' and op.srcs[0] in owners:
            owners[op.dest] = owners[op.srcs[0]]
    # Include shared linear forms, products, and quadratic combinations.
    packets = []
    for op in ops:
        if op.dest not in owners and len(users[op.dest]) >= 2:
            packets.append((op.dest, *users[op.dest]))
    for _ in range(attempts):
        moving = set(rng.choice(packets))
        packet = [op for op in ops if op.dest in moving]
        core = [op for op in ops if op.dest not in moving]
        indices = {op.dest: k for k, op in enumerate(core)}
        native = {op.dest: k - sum(prev.dest in moving for prev in ops[:k])
                  for k, op in enumerate(ops) if op.dest in moving}
        replica = defaultdict(list)
        for v, who in owners.items():
            replica[who].append(v)
        gaps = {}
        rewritten = defaultdict(list)
        for op in packet:
            lo = max(0, native[op.dest] - radius,
                     *(gaps[s] if s in gaps else indices.get(s, -1)+1
                       for s in op.srcs if s not in owners))
            hi = min(len(core), native[op.dest] + radius,
                     *(indices[v] for v in users[op.dest] if v not in moving))
            if lo > hi:
                break
            captures = [indices[v]+1 for s in op.srcs if s in owners
                        for v in replica[owners[s]] if v in indices and lo <= indices[v]+1 <= hi]
            local = min(hi,max(lo,native[op.dest]))
            preferred = [local, max(lo,local-1), min(hi,local+1), *captures]
            gap = rng.choice(preferred) if rng.random()<.55 else rng.randint(lo,hi)
            def route(s):
                if s not in owners:
                    return s
                live = [v for v in replica[owners[s]] if indices.get(v,-1)<gap]
                if s in live and rng.random()<.68:
                    return s
                return rng.choice(live)
            rewritten[gap].append(SSAOp(op.code,op.dest,tuple(map(route,op.srcs))))
            gaps[op.dest] = gap
        else:
            out = []
            for k in range(len(core)+1):
                out.extend(rewritten[k])
                if k<len(core):
                    out.append(core[k])
            if out != ops:
                yield canonicalize_ssa(SSAProgram(out,program.outputs))

def run(args):
    program,_ = parse_ir_to_ssa(Path(args.source).read_text())
    best = current = verify_and_score_ir(Path(args.source).read_text())
    best_program = program
    Path(args.output).write_text(Path(args.source).read_text())
    print('start',best,flush=True)
    start=time.monotonic()
    rng=random.Random(args.seed)
    cache={}
    counts=Counter()
    while time.monotonic()-start < args.seconds:
        for trial in plans(program,rng,args.radius,100):
            if time.monotonic()-start >= args.seconds:
                break
            key = tuple(trial.ops), trial.outputs
            if key in cache:
                continue
            # Periodic larger slack lets the chain cross shallow barriers.
            slack = (2 if counts['checked']%5==0 else 0)
            ir,cost,exact = measure(trial,cutoff=current+slack,limit=.18)
            counts['checked']+=1
            counts['decided']+=exact
            cache[key]=cost
            if not ir:
                continue
            if cost < best:
                best,best_program=cost,trial
                Path(args.output).write_text(ir)
                print('best',best,exact,dict(counts),flush=True)
            if cost <= current and (cost < current or rng.random()<.45) or slack and rng.random()<.18:
                current,program=cost,trial
                counts['accepted']+=1
                break
        if current>best+3:
            current,program=best,best_program
    print('done',best,current,dict(counts),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('source')
    parser.add_argument('output')
    parser.add_argument('--seed',type=int,default=253)
    parser.add_argument('--radius',type=int,default=8)
    parser.add_argument('--seconds',type=float,default=95)
    run(parser.parse_args())

"""Enumerate a shared pivot and all consumers crossing an exterior capture."""
import argparse
from collections import defaultdict
import random
import time
from pathlib import Path
from probe import measure
from search import SSAProgram, canonicalize_ssa, parse_ir_to_ssa, verify_and_score_ir

def variants(program,radius):
    ops=program.ops
    users=defaultdict(list)
    for op in ops:
        for v in op.srcs:
            users[v].append(op.dest)
    for pivot in ops:
        if pivot.code=='copy' or len(users[pivot.dest])<2:
            continue
        moved={pivot.dest,*users[pivot.dest]}
        packet=[op for op in ops if op.dest in moved]
        core=[op for op in ops if op.dest not in moved]
        indices={op.dest:i for i,op in enumerate(core)}
        captures={i for i,op in enumerate(core) if op.code=='copy'}
        natural={}
        n=0
        for op in ops:
            if op.dest in moved:
                natural[op.dest]=n
            else:
                n+=1
        gaps={}
        def visit(i,crossed):
            if i==len(packet):
                if crossed:
                    out=[]
                    inserted=defaultdict(list)
                    for op in packet:
                        inserted[gaps[op.dest]].append(op)
                    for k in range(len(core)+1):
                        out.extend(inserted[k])
                        if k<len(core):
                            out.append(core[k])
                    yield canonicalize_ssa(SSAProgram(out,program.outputs))
                return
            op=packet[i]
            home=natural[op.dest]
            low=max(0,home-radius,*(gaps[s] if s in gaps else indices.get(s,-1)+1 for s in op.srcs))
            high=min(len(core),home+radius,*(indices[s] for s in users[op.dest] if s not in moved))
            for k in range(low,high+1):
                gaps[op.dest]=k
                jumped=any(c in captures for c in range(min(k,home),max(k,home)))
                yield from visit(i+1,crossed or jumped)
            gaps.pop(op.dest,None)
        yield from visit(0,False)

def run(args):
    text=Path(args.source).read_text()
    prog,_=parse_ir_to_ssa(text)
    first=best=verify_and_score_ir(text)
    start=time.monotonic()
    seen=set()
    rng=random.Random(args.seed)
    Path(args.output).write_text(text)
    print('start',best,flush=True)
    for r in (2,3,4,5):
        options=list(variants(prog,r))
        rng.shuffle(options)
        for trial in options:
            if time.monotonic()-start>args.seconds:
                print('done',first,best,len(seen),flush=True)
                return
            key=tuple(trial.ops),trial.outputs
            if key in seen:
                continue
            seen.add(key)
            ir,cost,exact=measure(trial,cutoff=best,limit=.28)
            if ir and cost<best:
                best,prog=cost,trial
                Path(args.output).write_text(ir)
                print('best',best,exact,len(seen),flush=True)
        print('radius',r,'enumerated',len(options),'unique',len(seen),flush=True)
    print('done',first,best,len(seen),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('source')
    parser.add_argument('output')
    parser.add_argument('--seed',type=int,default=25381)
    parser.add_argument('--seconds',type=float,default=62)
    run(parser.parse_args())

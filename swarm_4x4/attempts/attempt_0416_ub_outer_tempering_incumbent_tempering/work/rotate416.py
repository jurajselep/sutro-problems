"""Rotate transposed product leaves and jointly rebuild incident capture trees."""
from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import combinations
from pathlib import Path
import argparse
import random
import time

from adjoint416 import WORK, SSAOp, SSAProgram, canonicalize_ssa, emit_ir_from_ssa
from joint416 import Aperture, Trace, optimize, signatures, parse_ir_to_ssa, verify_and_score_ir


def permute(trace, indexes, direction):
    products = [o for _,o in trace.math]
    positions = {op.dest:k for k,op in enumerate(trace.program.ops)}
    leaves = [products[i] for i in indexes]
    new = leaves[direction:] + leaves[:direction]
    for i,op in zip(indexes,new):
        products[i] = op
    rank = dict(positions)
    for i,o in enumerate(new):
        rank[o.dest] = positions[leaves[i].dest]

    owners = {trace.origins[s] for op in leaves for s in op.srcs}
    cells = {trace.owners[op.dest][1]+32 for op in leaves}
    deps = defaultdict(set)
    fixed = {}
    for op in trace.program.ops:
        if op.code == "copy" and trace.origins[op.dest] in owners:
            continue
        if op.code == "mul":
            new_sources = tuple(trace.origins[s] if trace.origins[s] in owners else s
                                for s in op.srcs)
            op = SSAOp(op.code,op.dest,new_sources)
        fixed[op.dest] = op
        deps[op.dest].update(s for s in op.srcs if s>=32)
    for a,b in zip(products,products[1:]):
        deps[b.dest].add(a.dest)
    users = defaultdict(list)
    ready = []
    for v in fixed:
        if not deps[v]:
            heappush(ready,(rank[v],v))
        for u in deps[v]:
            users[u].append(v)
    ordered = []
    while ready:
        _,v = heappop(ready)
        ordered.append(fixed[v])
        for u in users[v]:
            deps[u].remove(v)
            if not deps[u]:
                heappush(ready,(rank[u],u))
    assert len(ordered)==len(fixed)
    pg = canonicalize_ssa(SSAProgram(ordered,trace.program.outputs))
    # Use unique addresses solely to serialize SSA for the route backend.
    return Trace(emit_ir_from_ssa(pg,{i:i+1 for i in range(len(pg.ops)+32)})), owners, cells


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("input",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--window",choices=("mid","tail"),default="tail")
    parser.add_argument("--seconds",type=int,default=120)
    args=parser.parse_args()
    rng=random.Random(416)
    control=Trace((WORK/"control.ir").read_text())
    old_word,_,old_routes=signatures(control.program)
    root=Trace(args.input.read_text())
    best=verify_and_score_ir(args.input.read_text())
    anchor=31 if args.window=="tail" else 24
    slots=[t for _,t in root.uses[anchor]]
    indices=[i for i,(t,_) in enumerate(root.math) if min(abs(s-t) for s in slots)<=4096]
    variants=[(ix,d) for n in (2,3) for ix in combinations(indices,n)
              for d in range(1,n) if ix[-1]-ix[0]<=4]
    rng.shuffle(variants)
    counts=Counter()
    end=time.monotonic()+args.seconds
    for idx,(ids,d) in enumerate(variants):
        if time.monotonic()>=end:
            break
        scratch,owners,cells=permute(root,ids,d)
        ir=emit_ir_from_ssa(scratch.program,{i:i+1 for i in range(len(scratch.program.ops)+32)})
        trace = Aperture(ir,{anchor},control)
        changed = owners|cells|{anchor}
        status,bound,proposal=optimize(trace,changed,best-1,2.0,True,prune=True)
        print("trial",idx,ids,d,status,round(bound,6),sorted(changed),flush=True)
        counts[status]+=1
        if proposal:
            prog,_=parse_ir_to_ssa(proposal)
            word,_,routes=signatures(prog)
            if word==old_word or routes==old_routes:
                counts["filtered"]+=1
                continue
            best=verify_and_score_ir(proposal)
            args.output.write_text(proposal)
            print("best",best,flush=True)
    print("DONE",best,dict(counts),flush=True)


if __name__=="__main__":
    main()

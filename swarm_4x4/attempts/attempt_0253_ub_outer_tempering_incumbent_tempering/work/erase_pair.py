"""Enumerate removal of one or two captures with complete rerouting."""
import argparse
from collections import defaultdict
import itertools as it
from pathlib import Path
from probe import measure, tiles
from search import SSAOp, SSAProgram, canonicalize_ssa, parse_ir_to_ssa, verify_and_score_ir

def enumerate_routes(program,tile_id):
    rows,inner,cols,_ = tiles[tile_id]
    active = {4*i+k for i,k in it.product(rows,inner)}
    active.update(16+4*k+j for k,j in it.product(inner,cols))
    ops=program.ops
    owner={v:v for v in range(32)}
    aliases=defaultdict(list)
    for v in sorted(active):
        aliases[v].append(v)
    for op in ops:
        if op.code=='copy' and op.srcs[0] in owner:
            v=owner[op.dest]=owner[op.srcs[0]]
            if v in active:
                aliases[v].append(op.dest)
    sites=sorted(v for ac in aliases.values() for v in ac if v>=32)
    for size in (1,2):
        for erased in it.combinations(sites,size):
            rewrite=[]
            for op in ops:
                if op.dest in erased:
                    continue
                for i,s in enumerate(op.srcs):
                    if s in erased:
                        values=[v for v in aliases[owner[s]] if v<op.dest and v not in erased]
                        rewrite.append((op.dest,i,values))
            for routing in it.product(*(v for _,_,v in rewrite)):
                sources={(v,i):s for (v,i,_),s in zip(rewrite,routing)}
                reduced=[SSAOp(op.code,op.dest,tuple(sources.get((op.dest,i),s)
                                  for i,s in enumerate(op.srcs)))
                         for op in ops if op.dest not in erased]
                yield erased,canonicalize_ssa(SSAProgram(reduced,program.outputs))

def run(args):
    raw=Path(args.source).read_text()
    first=best=verify_and_score_ir(raw)
    Path(args.output).write_text(raw)
    for epoch in range(2):
        prog,_=parse_ir_to_ssa(Path(args.output).read_text())
        seen=set()
        variant_best=10**5
        start=best
        for erased,trial in enumerate_routes(prog,args.tile):
            key=tuple(trial.ops),trial.outputs
            if key in seen:
                continue
            seen.add(key)
            ir,cost,exact=measure(trial,limit=.28)
            if not ir:
                continue
            variant_best=min(cost,variant_best)
            if cost<best:
                best=cost
                Path(args.output).write_text(ir)
                print('best',best,exact,erased,flush=True)
        print('epoch',epoch,'tested',len(seen),'candidate floor',variant_best,flush=True)
        if start==best:
            break
    print('done',first,best,flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('tile',type=int)
    parser.add_argument('source')
    parser.add_argument('output')
    run(parser.parse_args())

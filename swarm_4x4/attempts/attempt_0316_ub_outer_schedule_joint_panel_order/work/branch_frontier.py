"""Refine the unrestricted lower-bound partition by additional frontier cuts."""
import argparse
from collections import Counter
from search import Trace, WORK
from mandatory_graph import unrestricted_bound
from pricing import indexed_bits


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--window",required=True)
    parser.add_argument("--budget",type=int,default=700)
    parser.add_argument("--split",action="append",default=[])
    parser.add_argument("--reverse",action="store_true")
    args=parser.parse_args()
    trace=Trace((WORK/"control.ir").read_text())
    lo,hi=map(int,args.window.split(":"))
    size=hi-lo
    full=(1<<size)-1
    pred=[sum(1<<(trace.birth[v]-lo-1) for v in set(op.srcs) if trace.birth[v]>lo)
          for op in trace.pg.ops[lo:hi]]
    for a,b in (tuple(map(int,s.split(":"))) for s in args.split):
        pred[b-lo] |= 1<<(a-lo)
    if args.reverse:
        dependencies=[0]*size
        for y,mask in enumerate(pred):
            for x in indexed_bits(mask):
                dependencies[x] |= 1<<y
    else:
        dependencies=pred
    base_edges=tuple((lo+x,lo+y) for y,mask in enumerate(pred) for x in indexed_bits(mask))
    stats=Counter()
    open_by_depth=Counter()
    pending=[(0,(),())]
    while pending and stats["certificates"]<args.budget:
        done, fences, chosen = pending.pop()
        level=done.bit_count()
        remainder=full^done
        bound,cliques=unrestricted_bound(trace,lo,hi,base_edges+fences)
        stats["certificates"]+=1
        if bound is None or bound>664:
            stats["excluded"]+=1
            continue
        if not remainder:
            stats["open_complete"]+=1
            print("open fixed order",chosen,bound,flush=True)
            continue
        if level%3==0:
            print("refine",level,chosen,bound,cliques,flush=True)
        for i in indexed_bits(remainder):
            if dependencies[i]&~done:
                continue
            early=lo+i
            later=[lo+j for j in indexed_bits(remainder^(1<<i))]
            new_fences=tuple((j,early) if args.reverse else (early,j) for j in later)
            pending.append((done|(1<<i),fences+new_fences,chosen+(early,)))
    for done,_,_ in pending:
        open_by_depth[done.bit_count()]+=1
    print("summary",dict(stats),"pending",dict(sorted(open_by_depth.items())),flush=True)


if __name__=="__main__":
    main()

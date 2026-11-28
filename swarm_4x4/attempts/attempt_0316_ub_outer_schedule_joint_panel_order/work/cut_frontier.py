"""Certify schedules by partitioning all orders through one ready-operation layer."""
import argparse
from collections import Counter
from pathlib import Path
from search import Trace, WORK
from mandatory_graph import unrestricted_bound
from pricing import indexed_bits


def layers(trace, left, right):
    pred = []
    for op in trace.pg.ops[left:right]:
        pred.append(sum(1<<(trace.birth[v]-left-1)
                        for v in set(op.srcs) if trace.birth[v]>left))
    layer = {0}
    full = (1<<len(pred))-1
    yield layer
    for _ in pred:
        layer = {mask | (1<<i) for mask in layer
                 for i in indexed_bits(full^mask) if not pred[i]&~mask}
        yield layer


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--window",required=True)
    p.add_argument("--anchor",type=Path,default=WORK/"control.ir")
    p.add_argument("--levels",default="")
    p.add_argument("--split",action="append",default=[])
    args=p.parse_args()
    trace=Trace(args.anchor.read_text())
    lo,hi=map(int,args.window.split(":"))
    selected=[int(i) for i in args.levels.split(",") if i]
    forced=[tuple(map(int,e.split(":"))) for e in args.split]
    all_layers=list(layers(trace,lo,hi))
    print("widths",*[len(l) for l in all_layers],flush=True)
    for level in selected:
        counts=Counter()
        for mask in sorted(all_layers[level]):
            earlier = [lo+i for i in indexed_bits(mask)]
            later = [lo+i for i in indexed_bits(((1<<(hi-lo))-1)^mask)]
            extra=tuple(forced)+tuple((x,y) for x in earlier for y in later)
            bound,cliques=unrestricted_bound(trace,lo,hi,extra)
            if bound is None or bound>664:
                counts["excluded"]+=1
            else:
                counts["open"]+=1
            print("mask",level,mask,bound,cliques,flush=True)
        print("layer",level,dict(counts),flush=True)


if __name__=="__main__":
    main()

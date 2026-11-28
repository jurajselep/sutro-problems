"""Recolor a saved single-seam order and check semantic release and cost."""
import argparse
from collections import Counter
import math

from seam import WORK, alloc, base, ops, panels, release, tags, uses

def breakdown(ir):
    trace, address = alloc.parse_ir_to_ssa(ir)
    sums = Counter()
    for op in trace.ops:
        sums[op.code] += sum(alloc.addr_cost(address[i]) for i in op.srcs)
    sums["exit"] = sum(alloc.addr_cost(address[i]) for i in trace.outputs)
    return dict(sums)

def solve(order_path, seam, output):
    order=tuple(map(int,order_path.read_text().split()))
    lo=panels[seam-1][-1]+1 if seam else 0
    hi=panels[seam+1][-1]+1
    while hi<len(ops) and ops[hi].code!="mul":
        hi+=1
    assert order[:lo]==tuple(range(lo))
    assert order[hi:]==tuple(range(hi,len(ops)))
    assert sorted(order[lo:hi])==list(range(lo,hi))
    early=release(order)
    assert early
    trace=alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
    assert len(trace.ops)==len(ops)
    peak=alloc.extract_liveness_and_cliques(trace)[-1]
    tier_cap=(peak+2)//2
    assert 2*tier_cap-1 >= peak
    # All intervals that were in this tier or above can share a tier
    # whose capacity covers the peak width. This removes any cost cap
    # assumption from the fixed-trace optimization.
    alloc.TIER_CAPS_8=tuple(2*t-1 for t in range(1,tier_cap+1))
    cost=math.inf
    for n_tier in sorted({7,8,tier_cap}):
        addr,cost,exact=alloc.solve_tier_exact(trace,max_tier=n_tier,time_limit=12)
        assert addr and exact
        ir=alloc.emit_ir_from_ssa(trace,addr)
        assert alloc.verify_and_score_ir(ir)==cost
        print("TIERS",n_tier,"score",cost,"peak",peak,"breakdown",breakdown(ir),flush=True)
        if output and n_tier==7:
            output.write_text(ir)
    print("CONTROL",breakdown((WORK/"control.ir").read_text()))
    print("WINDOW",lo,hi,"products",[(i,tags[ops[i].dest][1]) for i in order[lo:hi] if ops[i].code=="mul"])
    for tag,old,new in early:
        consumers=[i for i in uses[tag] if ops[i].code=="mul"]
        print("RELEASE",tag,old,new,"product positions",[order.index(i) for i in consumers])

if __name__=="__main__":
    from pathlib import Path
    p=argparse.ArgumentParser()
    p.add_argument("order",type=Path)
    p.add_argument("seam",type=int)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    solve(args.order,args.seam,args.output)

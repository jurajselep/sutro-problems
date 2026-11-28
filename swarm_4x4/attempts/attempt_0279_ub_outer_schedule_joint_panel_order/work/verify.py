"""Recolor the selected full trace and record its exact score and input releases."""
import argparse
from collections import Counter
from pathlib import Path
from panels import WORK, alloc, base, bounds, deps, ops, panels, release, tags

ap = argparse.ArgumentParser()
ap.add_argument("label")
ap.add_argument("seam",type=int)
ap.add_argument("--out",type=Path)
args = ap.parse_args()
lo,hi = bounds(args.seam)
order = tuple(map(int,(WORK/f"{args.label}.order").read_text().split()))
assert order[:lo] == tuple(range(lo))
assert order[hi:] == tuple(range(hi,len(ops)))
assert sorted(order[lo:hi]) == list(range(lo,hi))
pos = {i:p for p,i in enumerate(order)}
assert all(pos[d] < pos[i] for i in order for d in deps[i])
left,right = map(set,panels[args.seam:args.seam+2])
sides = [i in left for i in order if i in left or i in right]
assert sum(a!=b for a,b in zip(sides,sides[1:])) >= 2
early = release(order)
assert early

def costs(pg, addresses):
    counts=Counter()
    for op in pg.ops:
        counts[op.code] += sum(alloc.addr_cost(addresses[src]) for src in op.srcs)
    counts["exit"] = sum(alloc.addr_cost(addresses[o]) for o in pg.outputs)
    return dict(counts)

print("CONTROL", costs(*alloc.parse_ir_to_ssa((WORK/"control.ir").read_text())),flush=True)
print("RELEASE",early,"WINDOW",lo,hi,"PRODUCTS",[(i,tags[ops[i].dest]) for i in order[lo:hi] if ops[i].code=="mul"],flush=True)
trace = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
peak = alloc.extract_liveness_and_cliques(trace)[-1]
# All values assigned here or higher can be placed in this tier simultaneously.
max_tier = (peak+2)//2
assert 2*max_tier-1 >= peak
alloc.TIER_CAPS_8 = tuple(2*t-1 for t in range(1,max_tier+1))
for tier in sorted({7,max_tier}):
    addresses, cost, exact = alloc.solve_tier_exact(trace,max_tier=tier,time_limit=25)
    assert addresses and exact
    ir = alloc.emit_ir_from_ssa(trace,addresses)
    assert alloc.verify_and_score_ir(ir) == cost
    print("OPTIMUM",tier,cost,"peak",peak,"breakdown",costs(trace,addresses),flush=True)
    if tier == max_tier and args.out:
        args.out.write_text(ir)

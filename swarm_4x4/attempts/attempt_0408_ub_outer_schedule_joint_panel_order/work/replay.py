"""Replay the witness order, verify its exact cost and compare graph and tiers."""
import argparse
from collections import Counter
from pathlib import Path
import sys

from panel import ROOT, alloc, base, identity, ops, release, score

sys.path.insert(0, str(next(ROOT.glob("attempts/attempt_0316*/work"))))
from pricing import price

def counts(program, addresses):
    totals = Counter()
    for op in program.ops:
        totals[op.code] += sum(alloc.addr_cost(addresses[s]) for s in op.srcs)
    totals["exit"] = sum(alloc.addr_cost(addresses[s]) for s in program.outputs)
    return dict(totals)

def replay(path, candidate):
    order = tuple(map(int, path.read_text().split()))
    assert sorted(order) == list(identity)
    cost, exact, fresh = score(order, 20)
    assert fresh and exact
    if candidate:
        assert candidate.read_text() == fresh
    changed = [i for i, old in enumerate(order) if i != old]
    assert changed
    lo, hi = min(changed), max(changed)+1
    print("WINDOW",lo,hi,"ORDER",order[lo:hi],"RELEASE",release(order))
    pg = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
    _,_,_,reads,cliques,peak = alloc.extract_liveness_and_cliques(pg)
    tiers = (peak+2)//2
    caps = [2*t-1 for t in range(1,tiers+1)]
    floor, _, prices = price(reads,{sum(1<<v for v in c):caps for c in cliques})
    print("EXACT",cost,"PEAK",peak,"TIERS",tiers,"INTEGER_DUAL",floor/1024,"PRICE_ROWS",len(prices))
    print("READS",counts(*alloc.parse_ir_to_ssa(fresh)))

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("order",type=Path)
    ap.add_argument("--candidate",type=Path)
    args = ap.parse_args()
    replay(args.order,args.candidate)

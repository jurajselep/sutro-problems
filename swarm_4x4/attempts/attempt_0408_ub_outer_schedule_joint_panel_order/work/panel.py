"""Transpose a single phase boundary by prioritizing the last uses of an input."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import random
import sys

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[2]
sys.path[:0] = [str(ROOT.parent), str(next(ROOT.glob("attempts/attempt_0075*/work")))]
import exact_alloc as alloc

base, _ = alloc.parse_ir_to_ssa((WORK / "control.ir").read_text())
tags = alloc.decompile_semantics(base)
ops = base.ops
producer = {op.dest: i for i, op in enumerate(ops)}
parents = [set(producer[s] for s in op.srcs if s in producer) for op in ops]
uses = defaultdict(list)
products = {}
for i, op in enumerate(ops):
    if op.code == "mul":
        a, b = sorted(tags[s] for s in op.srcs)
        row, inner = a[1:]
        _, col = b[1:]
        products[i] = (row, col, inner)
    for tag in {tags[s] for s in op.srcs}:
        if tag[0] in ("A", "B"):
            uses[tag].append(i)

identity = tuple(range(len(ops)))

def release(order):
    where = {i: j for j, i in enumerate(order)}
    return [(tag, last, new) for tag, reads in uses.items()
            if sum(i in products for i in reads) == 4
            and (new := max(where[i] for i in reads)) < (last := max(reads))]

def score(order, seconds=2):
    order_index = {i: j for j, i in enumerate(order)}
    assert all(order_index[d] < order_index[i] for i in order for d in parents[i])
    program = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order], base.outputs))
    peak = alloc.extract_liveness_and_cliques(program)[-1]
    tiers = (peak + 2) // 2
    alloc.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, tiers+1))
    addresses, cost, exact = alloc.solve_tier_exact(program, max_tier=tiers, time_limit=seconds)
    if addresses:
        ir = alloc.emit_ir_from_ssa(program, addresses)
        assert alloc.verify_and_score_ir(ir) == cost
        return cost, exact, ir
    return cost, exact, None

def seam_orders(inner):
    left = [i for i, t in products.items() if t[2] == inner-1][-4:]
    right = [i for i, t in products.items() if t[2] == inner][:4]
    lo, hi = left[0]-1, right[-1]+1
    while hi < len(ops) and ops[hi].code == "add":
        hi += 1
    window = identity[lo:hi]
    halves = (set(left), set(right))
    for count in range(1, 4):
        for rows in combinations(range(4), count):
            for mask in range(1, 4):
                chosen = {i for s, half in enumerate(halves) if mask & (1 << s)
                          for i in half if products[i][0] in rows}
                for cut in range(lo, hi):
                    for fold in (False, True):
                        packet = {i for i in chosen if i >= cut}
                        if fold:
                            for i in window:
                                if ops[i].code == "add" and parents[i] & packet:
                                    packet.add(i)
                        for i in reversed(window):
                            if i in packet:
                                packet.update(d for d in parents[i] if d >= cut)
                        order = (identity[:cut] + tuple(sorted(packet))
                                 + tuple(i for i in identity[cut:] if i not in packet))
                        sides = [i in halves[0] for i in order if i in halves[0] | halves[1]]
                        if sum(a!=b for a,b in zip(sides,sides[1:])) >= 2:
                            yield (inner, rows, mask, cut, fold), order

def scan(trials, name):
    seen = set()
    counts = Counter()
    best = (float("inf"), 0)
    for label, order in trials:
        earlier = release(order)
        if not earlier or order in seen:
            continue
        seen.add(order)
        cost, exact, ir = score(order)
        counts[(cost, exact)] += 1
        print(label, cost, exact, earlier, flush=True)
        merit = (cost, -max(old-new for _,old,new in earlier))
        if ir and exact and merit < best:
            best = merit
            (WORK / f"{name}.ir").write_text(ir)
            (WORK / f"{name}.order").write_text(" ".join(map(str, order))+"\n")
            print("BEST", label, merit, flush=True)
    print("DONE", len(seen), sorted(counts.items()), flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=("pilot", "seams"))
    args = ap.parse_args()
    trials = [trial for inner in (1, 2, 3) for trial in seam_orders(inner)]
    random.Random(408).shuffle(trials)
    scan(trials[:65] if args.mode == "pilot" else trials, args.mode)

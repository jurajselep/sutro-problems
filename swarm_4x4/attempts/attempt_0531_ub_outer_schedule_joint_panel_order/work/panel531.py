"""Change one local panel boundary while keeping the SSA DAG fixed."""
import os
from collections import Counter, defaultdict
from pathlib import Path
import random
import sys

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
sys.path.insert(0, str(next(ROOT.glob("attempts/attempt_0075*/work"))))
import exact_alloc as ea

base, _ = ea.parse_ir_to_ssa((W / "control.ir").read_text())
ops = base.ops
tags = ea.decompile_semantics(base)
deps = tuple({v - 32 for v in op.srcs if v >= 32} for op in ops)
identity = tuple(range(len(ops)))
products = {}
uses = defaultdict(list)
for index, op in enumerate(ops):
    if op.code == "mul":
        a, b = sorted(tags[v] for v in op.srcs)
        products[index] = (a[1], b[2], a[2])
        for v in op.srcs:
            uses[v].append(index)
heavy = {v: reads for v, reads in uses.items() if len(reads) == 4}

def releases(order):
    position = {index: step for step, index in enumerate(order)}
    return [(tags[v], reads[-1], new) for v, reads in heavy.items()
            if (new := max(position[i] for i in reads)) < reads[-1]]

def recolor(order, seconds):
    where = {index: step for step, index in enumerate(order)}
    assert len(where) == len(ops) and all(where[d] < where[i] for i in order for d in deps[i])
    program = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
    peak = ea.extract_liveness_and_cliques(program)[-1]
    cap = (peak + 2) // 2
    ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, cap+1))
    addresses, cost, optimal = ea.solve_tier_exact(program, max_tier=cap, time_limit=seconds)
    if addresses is None:
        return cost, optimal, None
    ir = ea.emit_ir_from_ssa(program, addresses)
    assert ea.verify_and_score_ir(ir) == cost
    return cost, optimal, ir

def panel(lo, hi, priority, add_policy):
    remaining = set(range(lo, hi))
    order = []
    while remaining:
        ready = [i for i in remaining if not (deps[i] & remaining)]
        def key(i):
            if i in products:
                return (priority(i), i)
            if ops[i].code == "add" and add_policy:
                return (-2, i)
            return (min((priority(j) for j in remaining if j in products and i in deps[j]), default=1), i)
        step = min(ready, key=key)
        remaining.remove(step)
        order.append(step)
    return identity[:lo] + tuple(order) + identity[hi:]

def pilot():
    for v, reads in heavy.items():
        last = reads[-1]
        axis = int(tags[v][0] == "B")
        coord = products[last][axis]
        for left in (2, 4, 6, 9):
            for right in (1, 3):
                lo, hi = max(0, last-left), min(len(ops), last+right)
                yield (tags[v], lo, hi), panel(lo, hi, lambda i: -1 if products[i][axis] == coord else 1, False)

def scan(name, trials, seconds=1):
    seen = set()
    counts = Counter()
    best = (float("inf"), 0)
    for label, order in trials:
        earlier = releases(order)
        if order in seen or not earlier:
            continue
        seen.add(order)
        cost, optimal, ir = recolor(order, seconds)
        counts[cost, optimal] += 1
        print(label, cost, optimal, earlier, flush=True)
        if optimal and ir:
            merit = cost, -max(old-new for _, old, new in earlier)
            if merit < best:
                best = merit
                (W / f"{name}.ir").write_text(ir)
                (W / f"{name}.order").write_text(" ".join(map(str, order)) + "\n")
                print("BEST", best, label, flush=True)
    print("DONE", len(seen), counts, flush=True)

if __name__ == "__main__":
    if sys.argv[1] == "map":
        print(heavy)
        for i, op in enumerate(ops):
            print(i, op.code, products.get(i, tags[op.dest]), sorted(deps[i]))
    else:
        scan("pilot", pilot())

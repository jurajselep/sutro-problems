"""Compensating local basis shears, followed by per-tier allocation."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0009*/work"))))
import exact_alloc as ea


def shear(program, rows, cols, k, l, routing, reversed_outputs=frozenset()):
    operations = []
    alias = {v: v for v in range(32)}
    latest = alias.copy()
    forms = {}
    next_value = 32 + len(program.ops)

    def form(code, roots):
        nonlocal next_value
        if roots not in forms:
            sources = tuple(latest[r] if routing == "latest" else r for r in roots)
            operations.append(ea.SSAOp(code, next_value, sources))
            forms[roots] = next_value
            next_value += 1
        return forms[roots]

    for op in program.ops:
        sources = op.srcs
        if op.code == "copy":
            root = alias[sources[0]]
            alias[op.dest] = root
            latest[root] = op.dest
        elif op.code == "mul":
            a, b = sorted(sources, key=alias.__getitem__)
            i, inner = divmod(alias[a], 4)
            other_inner, j = divmod(alias[b] - 16, 4)
            assert inner == other_inner
            if i in rows and j in cols:
                if (i, j) in reversed_outputs and inner in (k, l):
                    inner = l if inner == k else k
                    a = latest[4*i+inner]
                    b = latest[16+4*inner+j]
                if inner == k:
                    sources = (form("add", (4*i+k, 4*i+l)), b)
                elif inner == l:
                    sources = (a, form("sub", (16+4*l+j, 16+4*k+j)))
        operations.append(ea.SSAOp(op.code, op.dest, sources))
    assert len(forms) == len(rows) + len(cols)
    return ea.canonicalize_ssa(ea.SSAProgram(operations, program.outputs))


def certified_floor(trace):
    """Relax tier eight capacity and verify a dyadic cut-price certificate."""
    n, _, _, reads, cuts, _ = ea.extract_liveness_and_cliques(trace)
    tiers = 8
    row = []
    col = []
    caps = []
    priced_cuts = []
    for cut in cuts:
        for t in range(1, tiers):
            cap = 2*t-1
            if len(cut) > cap:
                row.extend([len(caps)] * len(cut))
                col.extend(v*tiers+t-1 for v in cut)
                caps.append(cap)
                priced_cuts.append((cut, t-1, cap))
    ub = coo_matrix((np.ones(len(row)), (row, col)), shape=(len(caps), n*tiers)).tocsc()
    eq = coo_matrix((np.ones(n*tiers), (np.repeat(np.arange(n), tiers),
                                      np.arange(n*tiers))), shape=(n, n*tiers)).tocsc()
    costs = np.outer(reads, np.arange(1, tiers+1))
    lp = linprog(costs.ravel(), A_ub=ub, b_ub=caps, A_eq=eq, b_eq=np.ones(n),
                 method="highs")
    assert lp.success, lp.message
    scale = 2**20
    adjusted = costs.astype(np.int64)*scale
    penalty = 0
    for (cut, tier, cap), marginal in zip(priced_cuts, lp.ineqlin.marginals, strict=True):
        price = max(0, round(-float(marginal)*scale))
        if price:
            penalty += price*cap
            adjusted[cut, tier] += price
    return int(adjusted.min(axis=1).sum()) - penalty, scale


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expanded", action="store_true")
    args = parser.parse_args()
    text = (WORK/"frozen.ir").read_text()
    control, _ = ea.parse_ir_to_ssa(text)
    assert ea.verify_and_score_ir(text) == 665
    if not args.expanded:
        supports = [(i, i+1) for i in range(3)]
        panels = product(supports, repeat=2)
        routings = ["latest"]
    else:
        supports = [s for size in range(1, 5) for s in combinations(range(4), size)]
        panels = ((r, c) for r, c in product(supports, repeat=2)
                  if len(r) == 4 or len(c) == 4)
        routings = ["latest", "root"]
    best = float("inf")
    lowest = float("inf")
    stats = Counter()
    prefix = "expanded" if args.expanded else "probe"
    for (rows, cols), (k, l), routing in product(panels, permutations(range(4), 2), routings):
        trace = shear(control, rows, cols, k, l, routing)
        num, den = certified_floor(trace)
        lower = (num + den - 1)//den
        stats["cases"] += 1
        stats["excluded_664"] += lower > 664
        if num/den < lowest:
            lowest = num/den
            print("lowest", num, den, lower, rows, cols, k, l, routing, flush=True)
        if lower >= best:
            continue
        layout, score, optimal = ea.solve_tier_exact(trace, max_tier=8, time_limit=3)
        stats["allocated"] += 1
        if layout and score < best:
            ir = ea.emit_ir_from_ssa(trace, layout)
            assert ea.verify_and_score_ir(ir) == score
            best = score
            (WORK/f"{prefix}_best.ir").write_text(ir)
            print("best", score, optimal, rows, cols, k, l, routing,
                  Counter(op.code for op in trace.ops), flush=True)
    print("summary", dict(stats), lowest, best, flush=True)


if __name__ == "__main__":
    main()

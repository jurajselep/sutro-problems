"""Replay integer capacity prices and check the 664 cutoff for suffix splices."""
import argparse
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from splice import WORK, ea, splices

SCALE = 1_000_000
CAP = np.arange(1, 14, 2, dtype=np.int64)
TIERS = np.arange(1, 9, dtype=np.int64)


def prices_from_lp(birth, reads, cliques, steps):
    n = len(reads)
    rows, cols = [], []
    row_labels = []
    limits = []
    for clq in cliques:
        gap = max(birth[v] for v in clq)
        for t, cap in enumerate(CAP):
            if len(clq) > cap:
                rows.extend([len(limits)] * len(clq))
                cols.extend(8 * v + t for v in clq)
                row_labels.append((gap, t))
                limits.append(cap)
    ub = coo_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(limits), 8 * n)).tocsc()
    eq = coo_matrix(
        (np.ones(8 * n), (np.repeat(np.arange(n), 8), np.arange(8 * n))),
        shape=(n, 8 * n),
    ).tocsc()
    objective = (reads[:, None] * TIERS).ravel()
    solved = linprog(objective, A_ub=ub, b_ub=limits, A_eq=eq, b_eq=np.ones(n), bounds=(0, None))
    if not solved.success:
        raise RuntimeError(solved.message)
    price = np.zeros((steps + 2, 8), dtype=np.int64)
    for (gap, tier), marginal in zip(row_labels, solved.ineqlin.marginals):
        price[gap + 1, tier] += max(0, round(-marginal * SCALE))
    charge = int((price[:, :7] * CAP).sum())
    return price.cumsum(axis=0), charge


def integer_lower_bound(cumulative, charge, birth, end, reads):
    per_tier = SCALE * reads[:, None] * TIERS + cumulative[end] - cumulative[birth]
    total = int(per_tier.min(axis=1).sum()) - charge
    return (total + SCALE - 1) // SCALE


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--anchor", type=Path, default=WORK / "control.ir")
    parser.add_argument("--tail", type=Path)
    parser.add_argument("--route", default="recent")
    parser.add_argument("--single", action="store_true")
    parser.add_argument("--min-cut", type=int, default=1)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    pg = ea.parse_ir_to_ssa(args.anchor.read_text())[0]
    tail = ea.parse_ir_to_ssa(args.tail.read_text())[0] if args.tail else None
    by_length = {}
    results = Counter()
    candidates = splices(pg, not args.single, args.route, True, tail, args.min_cut)
    for cut, symmetry, trial in candidates:
        assert ea.verify_classical_ssa(trial)
        _, birth, end, reads, cliques, peak = ea.extract_liveness_and_cliques(trial)
        birth, end, reads = (np.asarray(data, dtype=np.int64) for data in (birth, end, reads))
        steps = len(trial.ops)
        saved_prices = by_length.setdefault(steps, [])
        if any(integer_lower_bound(p, c, birth, end, reads) >= 665 for p, c in reversed(saved_prices)):
            results["reused integer prices"] += 1
            continue
        p, c = prices_from_lp(birth, reads, cliques, steps)
        if integer_lower_bound(p, c, birth, end, reads) >= 665:
            results["new integer prices"] += 1
            saved_prices.append((p, c))
            del saved_prices[:-24]
            continue
        tiers = (peak + 2) // 2
        ea.TIER_CAPS_8 = tuple(2 * t - 1 for t in range(1, tiers + 1))
        assignment, cost, exact = ea.solve_tier_exact(trial, max_tier=tiers, time_limit=5)
        if exact:
            results["exact fallback"] += 1
        else:
            results["unresolved"] += 1
        print(cut, symmetry, cost, exact, flush=True)
        if assignment and cost < 665:
            ir = ea.emit_ir_from_ssa(trial, assignment)
            assert ea.verify_and_score_ir(ir) == cost
            args.out.write_text(ir)
            print("improvement", cost, flush=True)
            break
    print("summary", dict(results), flush=True)


if __name__ == "__main__":
    main()

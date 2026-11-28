"""Integer replay of LP price bounds on fixed restricted-transpose traces."""
import argparse
from collections import Counter
from itertools import product

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, kron

from panels import HERE, dependencies, ea, restrictions, rewrite


def lower_bound(trace):
    """Use an unlimited top tier at price 7 to relax all physical addresses."""
    count, _, _, reads, cliques, _ = ea.extract_liveness_and_cliques(trace)
    price = np.asarray(reads, dtype=np.int64)[:, None] * np.arange(1, 8)
    capacities = []
    rows, cols = [], []
    for live in cliques:
        for tier in range(6):
            capacity = 2 * tier + 1
            if len(live) > capacity:
                rows.extend([len(capacities)] * len(live))
                cols.extend(7 * value + tier for value in live)
                capacities.append(capacity)
    upper = coo_matrix(
        (np.ones(len(rows), dtype=np.int64), (rows, cols)),
        shape=(len(capacities), 7 * count),
    ).tocsc()
    choose_tier = kron(eye(count), np.ones((1, 7)), format="csc")
    cap = np.asarray(capacities, dtype=np.int64)
    solution = linprog(
        price.ravel(), A_ub=upper, b_ub=cap, A_eq=choose_tier,
        b_eq=np.ones(count), method="highs",
    )
    assert solution.success
    scale = 1 << 20
    multiplier = np.minimum(
        0, np.rint(solution.ineqlin.marginals * scale).astype(np.int64)
    )
    # Each value picks exactly one tier. Both the capacity term and its
    # cheapest adjusted tier contribution can be replayed with integers.
    reduced = scale * price - (upper.T @ multiplier).reshape(count, 7)
    numerator = int(cap @ multiplier + reduced.min(axis=1).sum())
    assert numerator / scale <= solution.fun + 1e-7
    return (numerator + scale - 1) // scale


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fibers", type=int, default=1)
    parser.add_argument("--sizes", type=int, nargs="+", default=[2, 3, 4])
    parser.add_argument("--reduction", nargs="+", default=["old", "chain", "split"])
    parser.add_argument("--routing", nargs="+", default=["incumbent", "recent", "root"])
    args = parser.parse_args()
    program, _ = ea.parse_ir_to_ssa((HERE / "frozen.ir").read_text())
    aliases, products = dependencies(program)
    seen = set()
    count = Counter()
    minimum = 10000
    for panel, mapping in restrictions(products, args.sizes, args.fibers):
        if all(slot == target for slot, target in mapping.items()):
            continue
        for routing, reduction in product(args.routing, args.reduction):
            trace = rewrite(program, aliases, mapping, routing, reduction)
            key = (tuple(trace.ops), trace.outputs)
            if key in seen:
                continue
            seen.add(key)
            bound = lower_bound(trace)
            count[bound] += 1
            if bound < minimum:
                minimum = bound
                print("minimum", minimum, panel, routing, reduction, flush=True)
            if len(seen) % 1000 == 0:
                print("progress", len(seen), minimum, flush=True)
    print("done", len(seen), min(count), sum(n for b, n in count.items() if b < 665), flush=True)


if __name__ == "__main__":
    main()

"""All-timing lower bound from deleting the split target's live interval."""
import argparse
from collections import Counter
from itertools import combinations

from exchange import WORK
from exact_alloc import (
    TIER_CAPS_8, coo_matrix, extract_liveness_and_cliques, linprog, np,
    parse_ir_to_ssa,
)
from price_boundary import SCALE


def relaxed_floor(weights, cliques):
    """Find nonnegative approximate prices, then replay them as integers."""
    size = len(weights)
    columns = []
    caps = []
    for clique in cliques:
        indices = 8 * np.asarray(clique, dtype=int)
        for tier, cap in enumerate(TIER_CAPS_8):
            if len(clique) > cap:
                columns.append(indices + tier)
                caps.append(cap)
    cols = np.concatenate(columns)
    rows = np.repeat(np.arange(len(columns)), list(map(len, columns)))
    matrix = coo_matrix((np.ones(len(cols)), (rows, cols)), shape=(len(caps), 8*size))
    eq = coo_matrix((np.ones(8*size), (np.repeat(np.arange(size), 8), np.arange(8*size))),
                    shape=(size, 8*size))
    costs = np.asarray(weights)[:, None] * np.arange(1, 10)
    result = linprog(costs[:, :8].ravel(), A_ub=matrix.tocsc(),
                     b_ub=caps, A_eq=eq.tocsc(), b_eq=np.ones(size), method="highs")
    assert result.success, result.message
    prices = np.maximum(0, np.rint(-SCALE * result.ineqlin.marginals)).astype(np.int64)
    reduced = costs * SCALE
    np.add.at(reduced, (cols // 8, cols % 8), prices[rows])
    numerator = int(reduced.min(axis=1).sum() - prices @ caps)
    return (numerator + SCALE - 1) // SCALE


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--paired", action="store_true")
    args = parser.parse_args()
    control, _ = parse_ir_to_ssa((WORK / "control.ir").read_text())
    _, _, _, reads, cliques, _ = extract_liveness_and_cliques(control)
    assert relaxed_floor(reads, cliques) == 665
    # Include both partial and final targets. All have exactly one original read.
    targets = {op.dest for op in control.ops if op.code in ("mul", "add")}
    floors = {}
    terminal_floors = {}
    _, birth, end, _, _, _ = extract_liveness_and_cliques(control)
    for target in sorted(targets):
        assert reads[target] == 1
        weights = list(reads)
        weights[target] = 0
        constraints = [tuple(v for v in c if v != target) for c in cliques]
        # Encode and decode each read two distinct live values, so they
        # cost at least 3 apiece. The restored value costs at least 1.
        floors[target] = relaxed_floor(weights, constraints) + 7
        # The restored target must also be present at its original read.
        # Give it a single-point live range in the relaxed instance.
        last = end[target]
        restored_clique = tuple(v for v in range(len(reads)) if birth[v] < last <= end[v])
        assert target in restored_clique
        terminal_floors[target] = relaxed_floor(reads, [*constraints, restored_clique]) + 6
    print("target floors", sorted(Counter(floors.values()).items()), flush=True)
    print("targets", len(targets), "min", min(floors.values()), flush=True)
    pending = {t for t in targets if floors[t] < 665}
    print("below incumbent", sorted(pending), flush=True)
    print("with restored-read clique", sorted(Counter(terminal_floors.values()).items()), flush=True)
    if not args.paired:
        return
    sums = [op.dest for op in control.ops if op.code == "add"]
    pairs = sorted(combinations(sums, 2),
                   key=lambda pair: sum(terminal_floors[v] for v in pair))
    pair_floor_counts = Counter()
    for first, second in pairs:
        cuts = {end[first], end[second]}
        # Without requiring separateness of the two targets in the relaxed
        # source trace, keep only their restored point intervals.
        capacities = [tuple(v for v in c if v not in (first, second)) for c in cliques]
        for cut in cuts:
            capacities.append(tuple(v for v in range(len(reads))
                                    if birth[v] < cut <= end[v]
                                    and (v not in (first, second) or end[v] == cut)))
        value = relaxed_floor(reads, capacities) + 12
        pair_floor_counts[value] += 1
        if value < 665:
            print("paired open", first, second, value, flush=True)
        if sum(pair_floor_counts.values()) % 200 == 0:
            print("pair progress", sum(pair_floor_counts.values()), min(pair_floor_counts), flush=True)
    print("pairs", sum(pair_floor_counts.values()), sorted(pair_floor_counts.items()), flush=True)


if __name__ == "__main__":
    main()

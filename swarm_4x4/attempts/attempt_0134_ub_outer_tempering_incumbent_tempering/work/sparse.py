"""Test sparse shear masks selected by complete first-generation copy routes."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path

from shear import (
    base, emit_ir_from_ssa, make_trace, products, semantics, solve_tier_exact,
    verify_and_score_ir,
)

def replica_groups(with_versions=False):
    consumers = defaultdict(list)
    destinations = {base.ops[slot].dest: (i, j) for (i, _, j), slot in products.items()}
    for op in base.ops:
        for src in op.srcs:
            consumers[src].append(op.dest)

    def leaves(value):
        if value in destinations:
            return {destinations[value]}
        return set().union(*(leaves(dest) for dest in consumers[value]))

    groups = defaultdict(set)
    for op in base.ops:
        if op.code != "copy":
            continue
        side, a, b = semantics[op.dest]
        inner = b if side == "A" else a
        cells = frozenset(leaves(op.dest))
        if cells:
            groups[side, inner].add((op.dest, cells) if with_versions else cells)
    return groups

def copy_descendants():
    descendants = {}
    for op in reversed(base.ops):
        if op.code == "copy":
            descendants.setdefault(op.dest, {op.dest})
            descendants.setdefault(op.srcs[0], set()).update(descendants[op.dest])
    return descendants

def main():
    groups = replica_groups()
    best = float("inf")
    output = Path(__file__).resolve().parent / "best-sparse.ir"
    for k, l in permutations(range(4), 2):
        groups_for_pair = sorted(
            groups["A", k] | groups["B", l], key=lambda cells: sorted(cells)
        )
        masks = {a | b for a, b in combinations(groups_for_pair, 2)}
        for cells in sorted(masks, key=lambda mask: (len(mask), sorted(mask))):
            rows = tuple(sorted({i for i, _ in cells}))
            cols = tuple(sorted({j for _, j in cells}))
            if len(cells) == len(rows) * len(cols):
                continue
            for capture in ("latest", "earlier"):
                trace = make_trace(rows, cols, k, l, capture, "alive", cells=cells)
                counts = Counter(op.code for op in trace.ops)
                assignment, cost, exact = solve_tier_exact(
                    trace, cutoff=best, max_tier=8, time_limit=1
                )
                status = "cost" if assignment else "excluded"
                print(k, l, sorted(cells), capture, status, cost, exact, counts["copy"],
                      flush=True)
                if assignment and cost < best:
                    best = cost
                    ir = emit_ir_from_ssa(trace, assignment)
                    assert verify_and_score_ir(ir) == best
                    output.write_text(ir)

if __name__ == "__main__":
    main()

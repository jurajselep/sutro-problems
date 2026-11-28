"""Forbid forming a shear from a replica whose product consumers are replaced."""
from itertools import combinations, permutations, product

from shear import emit_ir_from_ssa, here, make_trace, solve_tier_exact, verify_and_score_ir
from sparse import copy_descendants, replica_groups

def main():
    groups = replica_groups(with_versions=True)
    descendants = copy_descendants()
    indices = range(4)
    subsets = [s for size in range(1, 5) for s in combinations(indices, size)]
    rectangles = {frozenset(product(rows, cols)) for rows, cols in product(subsets, repeat=2)}
    best = float("inf")
    seen = set()
    for k, l in permutations(indices, 2):
        matching = groups["A", k] | groups["B", l]
        group_masks = {mask for _, mask in matching}
        masks = rectangles | {a | b for a, b in combinations(group_masks, 2)}
        for cells in sorted(masks, key=lambda mask: (len(mask), sorted(mask))):
            leaves = {value for value, mask in matching if mask <= cells}
            if not leaves:
                continue
            forbidden = set().union(*(descendants[v] for v in leaves))
            rows = tuple(sorted({i for i, _ in cells}))
            cols = tuple(sorted({j for _, j in cells}))
            for capture in ("latest", "earlier"):
                trace = make_trace(rows, cols, k, l, capture, "alive",
                                   cells=cells, forbidden=forbidden)
                copies = sum(op.code == "copy" for op in trace.ops)
                # Former copy descendants have no surviving data-flow consumers.
                assert copies <= 25 - len(forbidden)
                signature = tuple(trace.ops), trace.outputs
                if signature in seen:
                    continue
                seen.add(signature)
                assignment, cost, exact = solve_tier_exact(
                    trace, cutoff=best, max_tier=8, time_limit=1
                )
                status = "cost" if assignment else "excluded"
                print(k, l, sorted(cells), capture, status, cost, exact, copies, flush=True)
                if assignment and cost < best:
                    best = cost
                    ir = emit_ir_from_ssa(trace, assignment)
                    assert verify_and_score_ir(ir) == best
                    (here / "best-prune.ir").write_text(ir)

if __name__ == "__main__":
    main()

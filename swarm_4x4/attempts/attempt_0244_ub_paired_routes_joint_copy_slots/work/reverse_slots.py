"""Enumerate per-output term swaps for a one-row or one-column shear."""
from itertools import permutations, product

from shear import WORK, certified_floor, ea, shear


def main():
    frozen, _ = ea.parse_ir_to_ssa((WORK/"frozen.ir").read_text())
    whole = tuple(range(4))
    panels = [panel for i in whole for panel in (((i,), whole), (whole, (i,)))]
    lowest = float("inf")
    score_best = float("inf")
    tested = 0
    excluded = 0
    for (rows, cols), (k, l), mask in product(panels, permutations(whole, 2), range(1, 16)):
        flipped = {cell for bit, cell in enumerate(product(rows, cols)) if mask >> bit & 1}
        trace = shear(frozen, rows, cols, k, l, "latest", flipped)
        numerator, denominator = certified_floor(trace)
        ceiling = (numerator + denominator-1)//denominator
        tested += 1
        excluded += ceiling > 664
        if numerator/denominator < lowest:
            lowest = numerator/denominator
            print("lowest", numerator, denominator, rows, cols, k, l, mask, flush=True)
        if ceiling >= score_best:
            continue
        allocation, score, optimal = ea.solve_tier_exact(trace, max_tier=8, time_limit=3)
        if allocation and score < score_best:
            ir = ea.emit_ir_from_ssa(trace, allocation)
            assert ea.verify_and_score_ir(ir) == score
            score_best = score
            (WORK/"reverse_best.ir").write_text(ir)
            print("best", score, optimal, rows, cols, k, l, mask, flush=True)
    print("summary", tested, excluded, lowest, score_best, flush=True)


if __name__ == "__main__":
    main()

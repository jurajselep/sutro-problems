"""Solver-free cross-check of the exact tight-cut occupancy projection."""
from itertools import product

from nested_probe import check, work


def feasible(row, surcharge, pivot, low_permanent=None, high_prefix_read=False):
    _, _, _, n4, m4, q4, t0, _, _, e4, r9, r16, r25, _ = row
    assert (r16, r25) == (20, 10)
    caps = (4, 5, 7, 9, 10)
    tails = (t0 + 16, n4 + m4 + q4 + e4, r9, r16, r25, 0)
    budgets = [a - b for a, b in zip(tails, tails[1:])]
    for permanent in product(range(4), repeat=5):
        if sum(permanent) > 3 or permanent[pivot] == caps[pivot]:
            continue
        if low_permanent is not None and permanent[:2] != low_permanent:
            continue
        operands = [cap - p for cap, p in zip(caps, permanent)]
        for prefix in ((3, 4) if high_prefix_read else (None,)):
            max_exits = [min(cap, budget - a - (surcharge and band == pivot) - (band == prefix))
                         for band, (cap, budget, a) in enumerate(zip(caps, budgets, operands))]
            if any(lo > hi for lo, hi in zip(permanent, max_exits)):
                continue
            if permanent[0] <= 16 - e4 <= max_exits[0]:
                if sum(permanent[1:]) <= e4 <= sum(max_exits[1:]):
                    return True
    return False


if __name__ == "__main__":
    selected = [tuple(map(int, line.split()))
                for line in (work / "selected448.txt").read_text().splitlines()]
    cases = 0
    for row in selected:
        for surcharge, pivot, pair in product((False, True), range(4),
                [None, *((p4, p5) for p4 in range(4) for p5 in range(4 - p4))]):
            expected = check(row, surcharge, pivot_band=pivot, low_permanent=pair) is not None
            assert feasible(row, surcharge, pivot, pair) == expected
            cases += 1
        for surcharge in (False, True):
            expected = check(row, surcharge, pivot_band=3, high_prefix_read=True) is not None
            assert feasible(row, surcharge, 3, high_prefix_read=True) == expected
            cases += 1
    print(f"Solver-free enumeration matched CP-SAT on all {cases} tight-cut cases.")

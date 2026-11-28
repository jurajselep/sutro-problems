"""Rank-contraction Hall bound for disjoint linear creation components."""
from collections import Counter
from pathlib import Path
import json
import sys

from dual_hall import FRONTIER


def match(neighbors):
    owner = {}

    def visit(left, seen):
        for right in neighbors[left]:
            if right in seen:
                continue
            seen.add(right)
            if right not in owner or visit(owner[right], seen):
                owner[right] = left
                return True
        return False

    return sum(not visit(left, set()) for left in neighbors)


def row_bounds():
    results = []
    for line in FRONTIER.read_text().splitlines():
        info, data = line.split("|")
        idx, distinct, *_ = map(int, info.split())
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, data.split())
        merges = n0 + 4 + m4 + d - distinct
        components = 32 - merges
        high_missed = max(0, 28 - n4)
        old = max(0, 3 * high_missed - m4,
                  distinct + 3 * high_missed - (4 + m4 + n1 + d))
        demand = 6 * components - 2 * c
        slots = 2 * p + 10 * d
        deficit = max(0, demand - slots) if d <= 1 else None
        if deficit is not None:
            edges = {i: range(slots) for i in range(demand)}
            assert match(edges) == deficit
        results.append(dict(row=idx, distinct=distinct, products=p, cancellations=d,
                            merge_cap=merges, components=components,
                            demand=demand if d <= 1 else None, deficit=deficit, old=old))
    return results


def run():
    results = row_bounds()
    print(json.dumps(results, indent=2))
    summary = Counter((r["old"] > 0, r["deficit"] is not None and r["deficit"] > 0)
                      for r in results)
    print("Counts by (old deficit, new deficit)", dict(summary), file=sys.stderr)


if __name__ == "__main__":
    run()

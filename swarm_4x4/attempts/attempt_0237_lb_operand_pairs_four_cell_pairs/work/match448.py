"""Hall relaxation for the certified snapshot's native cap-448 projection."""
from collections import Counter
from pathlib import Path
import json
import sys


def hall(edges):
    owner = {}

    def visit(left, seen):
        for right in edges[left]:
            if right in seen:
                continue
            seen.add(right)
            if right not in owner or visit(owner[right], seen):
                owner[right] = left
                return True
        return False

    free = [left for left in edges if not visit(left, set())]
    reached = set(free)
    neighbors = set()
    todo = free.copy()
    while todo:
        for right in edges[todo.pop()]:
            if right not in neighbors:
                neighbors.add(right)
                if right in owner and owner[right] not in reached:
                    reached.add(owner[right])
                    todo.append(owner[right])
    assert neighbors == {right for left in reached for right in edges[left]}
    assert len(free) == len(reached) - len(neighbors)
    return len(free), len(reached), len(neighbors)


def probe(line):
    info, data = line.split('|')
    index, distinct, *_ = map(int, info.split())
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, data.split())
    capacity = 4 + m4 + n1 + d
    # A forced untouched-high direction has four high exact-product uses.
    # Its representative was already included in the distinct demands.
    untouched_high = max(0, 28 - n4)
    edges = {('representative', i): tuple(range(capacity)) for i in range(distinct)}
    for i in range(3 * untouched_high):
        edges['repeat-high', i] = tuple(range(m4))
    result = hall(edges)
    assert result[0] == max(0, 3 * untouched_high - m4, distinct + 3 * untouched_high - capacity)
    return dict(row=index, directions=distinct, capacity=capacity, high=m4,
                extra=3*untouched_high, deficit=result[0], left=result[1], right=result[2])


if __name__ == '__main__':
    rows = [probe(line) for line in Path(sys.argv[1]).read_text().splitlines()]
    print(json.dumps(rows, indent=2))
    print(Counter(r['deficit'] for r in rows), file=sys.stderr)

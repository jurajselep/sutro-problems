"""Exact arbitrary-order four-cell relaxation for K4,4 with deleted incidences."""
from itertools import combinations
from collections import Counter

EDGES = tuple((i, j) for i in range(4) for j in range(4, 8))

def fits(edges, vertices):
    neighbors = [0] * vertices
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    full = (1 << vertices) - 1
    reached = {0}
    for done in range(full):
        if done not in reached:
            continue
        todo = full ^ done
        boundary = sum(bool(neighbors[v] & todo) for v in range(vertices) if done & (1 << v))
        if boundary < 4:
            reached.update(done | (1 << v) for v in range(vertices) if todo & (1 << v))
    return full in reached

def one_split(edges, v):
    incident = tuple(e for e in edges if v in e)
    for count in range(1, len(incident)):
        for moved in combinations(incident[1:], count):
            yield tuple((8 if i == v else i, 8 if j == v else j) if (i,j) in moved else (i,j)
                        for i,j in edges)

for deleted_count in range(4):
    totals = Counter()
    for deleted in combinations(EDGES, deleted_count):
        edges = tuple(e for e in EDGES if e not in deleted)
        totals['orders exist without split'] += fits(edges, 8)
        totals['orders exist with at most one split'] += (
            fits(edges, 8) or any(fits(g, 9) for v in range(8) for g in one_split(edges, v)))
    print(deleted_count, dict(totals), flush=True)

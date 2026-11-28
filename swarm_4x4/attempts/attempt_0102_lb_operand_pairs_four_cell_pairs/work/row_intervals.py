"""Witness that Hall-tight product counts alone allow gap-free intervals.

The model keeps product operand identities, occurrence counts, the number
of slow product reads, and four initial cheap operands. It has abstract
births and does not impose symbolic matrix multiplication or ADD/SUB dataflow.
"""
from collections import Counter
from pathlib import Path

rows = [tuple(map(int, line.split())) for line in
        Path(__file__).with_name("rows440.txt").read_text().splitlines()]

def intervals(row):
    _, n0, _, _, m4, _, _, products, *tail = row
    d = tail[-1]
    distinct = 120 - 2 * products
    assert distinct == 4 + m4 + n0 - 16 + d
    long_components = products - distinct // 2
    short_components = (distinct - 4 * long_components) // 2
    lengths = [3] * long_components + [1] * short_components
    assert sum(lengths) == products

    # Use a disjoint union of paths, reserving the four initial cells for
    # the first path. A slow read may replace a unique leaf occurrence.
    start = 0
    edges = []
    leaves = []
    for component, length in enumerate(lengths):
        if component:
            leaves.extend((start, start + length))
        edges.extend((start+i, start+i+1) for i in range(length))
        start += length+1
    assert start == distinct and len(leaves) >= m4
    slow = set(leaves[:m4])
    assert sum(x in slow for edge in edges for x in edge) == m4
    first = {}
    last = {}
    for t, e in enumerate(edges):
        for x in e:
            if x not in slow:
                first.setdefault(x, t)
                last[x] = t
    for x in range(4):
        assert x in first
        first[x] = 0
    peak = max(sum(l <= t <= last[x] for x, l in first.items()) for t in range(products))
    assert peak <= 4
    assert len(first)-4 == n0-16+d
    return products, distinct, peak

print('witnesses by (products, distinct directions, peak interval overlap):')
print(dict(sorted(Counter(map(intervals, rows)).items())))

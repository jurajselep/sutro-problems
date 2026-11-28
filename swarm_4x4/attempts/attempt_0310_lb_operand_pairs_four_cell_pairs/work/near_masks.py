"""Exact caps for a shared near-character mask from all four-tag multisets."""
from collections import defaultdict
from functools import reduce
from itertools import combinations, combinations_with_replacement
from operator import xor
import json

def spectrum():
    patterns = defaultdict(set)
    for tags in combinations_with_replacement(range(16), 4):
        degree = [sum((f & t).bit_count() % 2 for t in tags) for f in range(1, 16)]
        mask = lambda d: sum(1 << i for i, k in enumerate(degree) if k == d)
        patterns[degree.count(0)].add((mask(4), mask(3)))
    return patterns

def capacity(patterns, near):
    return max(2 * (near & a).bit_count() + (near & b).bit_count() for a, b in patterns)

if __name__ == '__main__':
    patterns = spectrum()
    full = patterns[0]
    # Five distinct nonzero points with XOR zero cannot contain a
    # proper dependence: the complementary subset would have size <= 2.
    circuits = [sum(1 << (f-1) for f in points)
                for points in combinations(range(1,16), 5)
                if reduce(xor,points) == 0]
    assert len(circuits) == 168
    assert set(circuits) == {a | b for a,b in full}
    histogram = defaultdict(int)
    for near in range(1 << 15):
        cap = capacity(full, near)
        assert cap == (1 + max((near & c).bit_count() for c in circuits) if near else 0)
        histogram[near.bit_count(), cap] += 1
    print(json.dumps(sorted((u, cap, n) for (u, cap), n in histogram.items())))
    line = sum(1 << (f-1) for f in (1, 2, 3))
    assert capacity(full, line) == 3
    print('patterns by visibility loss:', {loss: len(ps) for loss, ps in sorted(patterns.items())})

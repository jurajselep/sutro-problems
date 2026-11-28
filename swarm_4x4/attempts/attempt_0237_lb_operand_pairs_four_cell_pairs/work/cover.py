"""Exact relabeling test using disjoint K4,4 blocks and their event matchings."""
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys
from time import monotonic

from relabel import score, support
from slice_hall import stage_events


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def solve(masks, n, seconds):
    neighbors = [sum(1 << v for v, events in enumerate(row) if events) for row in masks]
    deadline = monotonic() + seconds
    tests = 0

    @lru_cache(maxsize=None)
    def cover(remaining):
        nonlocal tests
        if not remaining:
            return ()
        vs = tuple(vertices(remaining))
        root = min(vs, key=lambda v: (neighbors[v] & remaining).bit_count())
        if (neighbors[root] & remaining).bit_count() < 4:
            return None
        # Every completion assigns root to one block. Swapping the two sides
        # preserves the edge masks and block Hall condition.
        for peers in combinations((v for v in vs if v != root), 3):
            if monotonic() >= deadline:
                raise TimeoutError
            a = (root, *peers)
            amask = sum(1 << v for v in a)
            common = remaining & ~amask
            for v in a:
                common &= neighbors[v]
            if common.bit_count() < 4:
                continue
            tried = set()
            for b in combinations(vertices(common), 4):
                used = amask | sum(1 << v for v in b)
                if used in tried:
                    continue
                tests += 1
                if score([masks[x][y] for x in a for y in b], n) < 16:
                    continue
                tried.add(used)
                rest = cover(remaining ^ used)
                if rest is not None:
                    return ((a, b), *rest)
        return None

    try:
        result = cover((1 << 32) - 1)
        status = 'feasible' if result else 'infeasible'
    except TimeoutError:
        result = None
        status = 'timeout'
    if result:
        assert len({v for pair in result for part in pair for v in part}) == 32
        assert all(score([masks[x][y] for x in a for y in b], n) == 16 for a, b in result)
    return status, result, tests, cover.cache_info().currsize


if __name__ == '__main__':
    results = {}
    for path in sorted(Path(sys.argv[1]).glob('anchor-*.json')):
        data = json.loads(path.read_text())
        for mode in ('same-tier', 'retimed'):
            events = stage_events(data, mode)
            key = f'{path.stem} {mode}'
            result = solve(support(events), len(events), float(sys.argv[2]))
            results[key] = result
            print(key, result, flush=True, file=sys.stderr)
    print(json.dumps(results, indent=2))

"""Exhaust tight covers of two-character union graphs and check common supports."""
from collections import deque
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def multiply(a, b):
    result = 0
    for i in bits(b):
        term = a << i
        for j in range(6, 3, -1):
            if term & (1 << j):
                term ^= 0b10011 << (j - 4)
        result ^= term
    return result


def graphs(path):
    words = iter(map(int, path.read_text().split()))
    for key in words:
        size, products = next(words), next(words)
        yield key, size, [tuple(next(words) for _ in range(3)) for _ in range(products)]


def forms(size, edges):
    result = [[0] * size for _ in range(16)]
    for u, v, tag in edges:
        for f in range(1, 16):
            if (f & tag).bit_count() % 2:
                result[f][u] ^= 1 << v
                result[f][v] ^= 1 << u
    return result


def covers_at_most(full, matrices, limit):
    union = [0] * len(matrices[0])
    for rows in matrices:
        for vertex, row in enumerate(rows):
            union[vertex] |= row
    covers = set()

    @lru_cache(None)
    def feasible(remaining):
        budget = limit - (full ^ remaining).bit_count()
        if budget < 0:
            return False
        return all(rank(rows[i] & remaining for i in bits(remaining)) <= 2 * budget
                   for rows in matrices)

    def search(remaining):
        if not feasible(remaining):
            return
        adjacent, pivot = max(((union[i] & remaining, i) for i in bits(remaining)),
                              key=lambda cell: cell[0].bit_count(), default=(0, 0))
        if not adjacent:
            covers.add(full ^ remaining)
            return
        search(remaining ^ (1 << pivot))
        search(remaining ^ adjacent)

    search(full)
    return covers


def inspect(key, size, edges):
    matrices = forms(size, edges)
    ranks = [rank(rows) for rows in matrices][1:]
    assert min(ranks) >= 32
    full = (1 << size) - 1
    cover_sources = {}
    pairs_tested = 0
    for first, second in combinations(range(1, 16), 2):
        ratio = next(x for x in range(1, 16) if multiply(x, first) == second)
        if multiply(multiply(ratio, ratio), ratio) == 1:
            continue
        if max(ranks[first - 1], ranks[second - 1]) > 32:
            continue
        pairs_tested += 1
        for cover in covers_at_most(full, [matrices[first], matrices[second]], 16):
            cover_sources.setdefault(cover, []).append((first, second))

    pending = set(cover_sources)
    components = []
    while pending:
        start = min(pending)
        pending.remove(start)
        queue = deque([start])
        members = [start]
        core = full
        links = []
        while queue:
            cover = queue.popleft()
            core &= full ^ cover
            neighbors = sorted(other for other in pending if (other ^ cover).bit_count() <= 6)
            for other in neighbors:
                pending.remove(other)
                queue.append(other)
                members.append(other)
                links.append([cover, other])
        row_ranks = [rank(rows[i] for i in bits(core)) for rows in matrices[1:]]
        components.append({"size": len(members), "core": list(bits(core)),
                           "row_ranks": row_ranks, "covers": members, "links": links})

    return {"graph": key, "D": size, "P": len(edges), "ranks": ranks,
            "pairs_tested": pairs_tested, "cover_sources": cover_sources,
            "components": components,
            "reject": any(min(c["row_ranks"]) < 16 for c in components)}


def main():
    archive = Path(sys.argv[1])
    results = []
    for key, size, edges in graphs(archive):
        result = inspect(key, size, edges)
        print(key, size, len(edges), result["pairs_tested"], len(result["cover_sources"]),
              len(result["components"]),
              min((min(c["row_ranks"]) for c in result["components"]), default=None),
              result["reject"], flush=True)
        results.append(result)
    Path(__file__).with_name("tight_covers.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()

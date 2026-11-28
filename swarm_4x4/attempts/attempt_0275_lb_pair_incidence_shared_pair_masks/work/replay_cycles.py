"""Replay the four-cycle exclusion using exhaustive image and function tables."""
from collections import Counter
from itertools import combinations, product

from probe import INVERSE


def parity(x):
    return x.bit_count() & 1


def map_word(columns, vector):
    value = 0
    for i, col in enumerate(columns):
        if vector >> i & 1:
            value ^= col
    return value


def inverse_tables():
    tables = []
    nullities = []
    for pattern in range(16):
        columns = [0] * 4
        for i in range(4):
            j = (i + 1) % 4
            if pattern >> i & 1:
                columns[i] |= 1 << j
                columns[j] |= 1 << i
        lifts = {map_word(columns, x): x for x in range(16)}
        tables.append(lifts)
        nullities.append(sum(c != 0 for c in columns) - (len(lifts).bit_length() - 1))
    return tables, nullities


def relation_rank(tables, patterns):
    first, second, third = (tables[p] for p in patterns)
    common = sorted(first.keys() & second.keys() & third.keys())
    functions = {
        tuple(parity((first[x] ^ second[x] ^ third[x]) & y) for y in common)
        for x in common
    }
    assert len(functions).bit_count() == 1
    return len(functions).bit_length() - 1


def main():
    tables, nullity = inverse_tables()
    rank_lookup = {p: relation_rank(tables, p)
                   for p in product(range(16), repeat=3)}
    triples = [(f, g, h) for f, g, h in combinations(range(1, 16), 3)
               if INVERSE[f] ^ INVERSE[g] ^ INVERSE[h] == 0]
    selections = [tuple(parity(t & f) for f in range(16)) for t in range(16)]
    counts = Counter()
    blockers = set()
    for tags in product(range(1, 16), repeat=4):
        patterns = tuple(sum(selections[t][f] << i for i, t in enumerate(tags))
                         for f in range(16))
        defect = sum(nullity[p] for p in patterns)
        if defect > 2:
            continue
        counts[defect] += 1
        ranks = [rank_lookup[tuple(patterns[c] for c in ts)] for ts in triples]
        assert set(ranks) == {0, 4}
        blockers.add(tuple(ts for ts, rank in zip(triples, ranks) if rank))
    assert counts == {0: 420} and len(blockers) == 35
    # A demand of two on each bad triple allows all variables to be
    # capped at two. Enumerate all relevant assignments of total cost at most eight.
    minimums = Counter()
    for bad in blockers:
        relevant = sorted({c for ts in bad for c in ts})
        index = {c: i for i, c in enumerate(relevant)}
        checked = [tuple(index[c] for c in ts) for ts in bad]
        best = 9
        for values in product(range(3), repeat=len(relevant)):
            cost = sum(values)
            if cost < best and all(sum(values[i] for i in ts) >= 2 for ts in checked):
                best = cost
        minimums[best] += 1
    assert minimums == {8: 35}
    print("Oriented four-cycles by nullity through 2:", dict(counts))
    print("Distinct obstruction systems by exact minimum half-rank surplus:", dict(minimums))


if __name__ == "__main__":
    main()

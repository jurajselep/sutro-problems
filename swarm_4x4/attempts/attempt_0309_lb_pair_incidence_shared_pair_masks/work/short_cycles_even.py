"""Enumerate simple cycle patterns with total active nullity at most two."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import sys

from cycles import TRIPLES, minimum_correction_units
from replay_cycles import map_word, relation_rank


def tables(size):
    lifts, nullities = [], []
    for pattern in range(1 << size):
        columns = [0] * size
        for i in range(size):
            if pattern >> i & 1:
                j = (i + 1) % size
                columns[i] ^= 1 << j
                columns[j] ^= 1 << i
        preimages = {map_word(columns, x): x for x in range(1 << size)}
        lifts.append(preimages)
        nullities.append(sum(c != 0 for c in columns) - (len(preimages).bit_length() - 1))
    return lifts, nullities


def all_patterns(nullities, budget=4):
    """Append the selection word of one binary basis character at a time."""
    def extend(words, defect, used):
        if len(words) == 16:
            if used == len(nullities) - 1:
                yield words, defect
            return
        for row, row_defect in enumerate(nullities):
            if row_defect % 2 or defect + row_defect > budget:
                continue
            new = [row ^ word for word in words]
            new_defect = defect + sum(nullities[word] for word in new)
            if new_defect <= budget and all(nullities[p] % 2 == 0 for p in new):
                yield from extend(words + new, new_defect, used | row)
    return extend([0], 0, 0)


def canonical_tags(words, size):
    tags = tuple(sum(((words[1 << i] >> j) & 1) << i for i in range(4)) for j in range(size))
    return tags if all(tags <= q[i:] + q[:i]
                       for q in (tags, tags[::-1]) for i in range(size)) else None


def main():
    size = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    lifts, nullities = tables(size)

    @lru_cache(None)
    def rank(patterns):
        return relation_rank(lifts, patterns)

    histogram = Counter()
    witnesses = {}
    # A six-cycle of rank surplus above 12 is unavailable at (36,51).
    # Stop the recurrence at six units to keep this independent of higher minima.
    @lru_cache(None)
    def fits(constraints, budget):
        if not constraints:
            return True
        if budget == 0:
            return False
        tri, _ = constraints[0]
        return any(fits(tuple((ts, demand - (c in ts)) for ts, demand in constraints
                              if demand > (c in ts)), budget - 1)
                   for c in tri)

    for words, defect in all_patterns(nullities):
        tags = canonical_tags(words, size)
        if tags is None:
            continue
        constraints = []
        for tri in TRIPLES:
            r = rank(tuple(sorted(words[c] for c in tri)))
            assert r % 2 == 0
            if r:
                constraints.append((tri, r // 2))
        max_units = 4
        if fits(tuple(constraints), max_units):
            cost = minimum_correction_units(tuple(constraints))
            witnesses.setdefault(f"{defect}/{cost}", tags)
        else:
            cost = "over-budget"
        histogram[f"{defect}/{cost}"] += 1
    output = dict(size=size, histogram=histogram, examples=witnesses)
    Path(__file__).with_name(f"cycles_even_{size}.json").write_text(json.dumps(output, indent=2) + "\n")
    print(output, flush=True)


if __name__ == "__main__":
    main()

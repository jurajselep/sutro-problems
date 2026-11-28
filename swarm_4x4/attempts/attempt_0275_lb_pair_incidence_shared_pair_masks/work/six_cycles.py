"""Enumerate six-cycle patterns with total active nullity at most two."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json

from cycles import TRIPLES, minimum_correction_units
from replay_cycles import map_word, relation_rank


def tables():
    lifts, nullities = [], []
    for pattern in range(64):
        columns = [0] * 6
        for i in range(6):
            if pattern >> i & 1:
                j = (i + 1) % 6
                columns[i] ^= 1 << j
                columns[j] ^= 1 << i
        preimages = {map_word(columns, x): x for x in range(64)}
        lifts.append(preimages)
        nullities.append(sum(c != 0 for c in columns) - (len(preimages).bit_length() - 1))
    return lifts, nullities


def all_patterns(nullities, budget=2):
    """Append the selection word of one binary basis character at a time."""
    def extend(words, defect, used):
        if len(words) == 16:
            if used == 63:
                yield words, defect
            return
        for row, row_defect in enumerate(nullities):
            if defect + row_defect > budget:
                continue
            new = [row ^ word for word in words]
            new_defect = defect + sum(nullities[word] for word in new)
            if new_defect <= budget:
                yield from extend(words + new, new_defect, used | row)
    return extend([0], 0, 0)


def canonical_tags(words):
    tags = tuple(sum(((words[1 << i] >> j) & 1) << i for i in range(4)) for j in range(6))
    return tags if all(tags <= q[i:] + q[:i]
                       for q in (tags, tags[::-1]) for i in range(6)) else None


def main():
    lifts, nullities = tables()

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
        tags = canonical_tags(words)
        if tags is None:
            continue
        constraints = []
        for tri in TRIPLES:
            r = rank(tuple(sorted(words[c] for c in tri)))
            assert r % 2 == 0
            if r:
                constraints.append((tri, r // 2))
        max_units = (12 - defect) // 2
        if fits(tuple(constraints), max_units):
            cost = minimum_correction_units(tuple(constraints))
            witnesses.setdefault(f"{defect}/{cost}", tags)
        else:
            cost = "over-budget"
        histogram[f"{defect}/{cost}"] += 1
    output = dict(histogram=histogram, examples=witnesses)
    Path(__file__).with_name("six_cycles.json").write_text(json.dumps(output, indent=2) + "\n")
    print(output, flush=True)


if __name__ == "__main__":
    main()

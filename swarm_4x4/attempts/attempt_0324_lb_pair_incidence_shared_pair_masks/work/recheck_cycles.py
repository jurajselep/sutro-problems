"""Replay the short-cycle portion of the inherited high-rank-major exclusion."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(next(Path('..').glob('attempt_0309_*/work'))))
from short_cycles_four import tables, all_patterns, canonical_tags
from replay_cycles import relation_rank
from cycles import TRIPLES

@lru_cache(None)
def feasible(constraints, units):
    if not constraints:
        return True
    if units == 0:
        return False
    triple, need = constraints[0]
    return any(feasible(tuple((ts, r-(f in ts)) for ts,r in constraints if r > (f in ts)),
                        units-1) for f in triple)

for n in (3,4,5,6):
    lifts, nullity = tables(n)
    histogram = Counter()

    @lru_cache(None)
    def rank(patterns):
        return relation_rank(lifts, patterns)

    for words, defect in all_patterns(nullity, 2):
        if canonical_tags(words,n) is None:
            continue
        constraints = tuple((tr,r//2) for tr in TRIPLES
                            if (r := rank(tuple(sorted(words[f] for f in tr)))))
        assert not feasible(constraints,(12-defect)//2)
        histogram[defect] += 1
    print(n,dict(histogram),flush=True)

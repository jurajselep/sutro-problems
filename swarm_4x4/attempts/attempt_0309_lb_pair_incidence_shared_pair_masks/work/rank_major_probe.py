"""Filter a local cycle by four rank-34 characters and at least five size majors."""
from collections import Counter
from itertools import combinations
from functools import lru_cache
from cycles import TRIPLES
from short_cycles_even import all_patterns, canonical_tags, tables
from replay_cycles import relation_rank
import sys

def main(n):
    lifts, nullities = tables(n)
    triple_masks = [sum(1 << f for f in tr) for tr in TRIPLES]
    major_masks = tuple(sum(1 << f for f in fs)
                        for fs in combinations(range(1,16),4))
    @lru_cache(None)
    def rank(p):
        return relation_rank(lifts,p)
    @lru_cache(None)
    def admissible(dark, constraints):
        return any(dark & ~mask and all((mask & triple).bit_count() >= d
                                       for triple,d in constraints)
                   for mask in major_masks)
    hist, examples = Counter(), {}
    for words, defect in all_patterns(nullities):
        tags = canonical_tags(words,n)
        if tags is None or defect != 4:
            continue
        nontrivial = sum(1 << f for f,w in enumerate(words) if nullities[w])
        # Small demands go last, for early rejection.
        constraints = tuple(sorted(((mask, r//2) for mask, tr in zip(triple_masks,TRIPLES)
            if (r := rank(tuple(sorted(words[c] for c in tr))))), key=lambda x:-x[1]))
        ok = admissible(nontrivial, constraints)
        hist[ok] += 1
        examples.setdefault(ok, tags)
    print(n, hist, examples, admissible.cache_info(), flush=True)
if __name__ == '__main__':
    main(int(sys.argv[1]))

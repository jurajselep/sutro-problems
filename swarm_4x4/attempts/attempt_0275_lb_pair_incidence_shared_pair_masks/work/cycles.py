"""Census of local failures of the shared-image inverse relation on four-cycles."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

from probe import INVERSE, dot, echelon, graph_matrices, intersect, reduce_word

CHARACTERS = range(1, 16)
TRIPLES = [ts for ts in combinations(CHARACTERS, 3)
           if INVERSE[ts[0]] ^ INVERSE[ts[1]] ^ INVERSE[ts[2]] == 0]


@lru_cache(None)
def restriction_rank(patterns):
    bases = [echelon(columns) for columns in patterns]
    common = list(column for column, _ in bases[0].values())
    for basis in bases[1:]:
        common = intersect(common, basis)
    gram = [sum((sum(dot(reduce_word(x, 0, basis)[1], y) for basis in bases) % 2) << j
                for j, y in enumerate(common))
            for x in common]
    return len(echelon(gram))


@lru_cache(None)
def hitting_number(triples):
    if not triples:
        return 0
    return 1 + min(hitting_number(tuple(t for t in triples if c not in t)) for c in triples[0])


@lru_cache(None)
def minimum_correction_units(constraints):
    """Exact minimum total half-rank surplus covering the local triple ranks."""
    if not constraints:
        return 0
    triple, _ = constraints[0]
    return 1 + min(
        minimum_correction_units(tuple((ts, demand - (c in ts))
                                       for ts, demand in constraints
                                       if demand > (c in ts)))
        for c in triple
    )


def canonical(tags):
    reverse = tags[::-1]
    return min(orientation[i:] + orientation[:i]
               for orientation in (tags, reverse) for i in range(4))


def main():
    histogram = Counter()
    robust_histogram = Counter()
    obstruction_count = Counter()
    near_clean_costs = Counter()
    witnesses = {}
    nonsingular_profiles = {}
    for tags in product(CHARACTERS, repeat=4):
        if canonical(tags) != tags:
            continue
        matrices = graph_matrices([(i, (i + 1) % 4, t) for i, t in enumerate(tags)], 4)
        ranks = {ts: restriction_rank(tuple(tuple(matrices[c]) for c in ts)) for ts in TRIPLES}
        bad = tuple(ts for ts, rank in ranks.items() if rank)
        hit = hitting_number(bad)
        histogram[hit] += 1
        obstruction_count[len(bad)] += 1
        nullity = sum(sum(x != 0 for x in a) - len(echelon(a)) for a in matrices.values())
        if nullity <= 6:
            cost = minimum_correction_units(tuple((ts, ranks[ts] // 2) for ts in bad))
            near_clean_costs[nullity, cost] += 1
        if nullity == 0:
            assert all(ranks[ts] == 4 for ts in bad)
            robust_histogram[hit] += 1
            nonsingular_profiles[tags] = [sum(1 << c for c in ts) for ts in bad]
        if hit not in witnesses:
            witnesses[hit] = dict(tags=tags, bad_triples=bad)
    major_masks = {}
    for major_count in (3, 4, 5, 6):
        possibilities = Counter()
        for major in combinations(CHARACTERS, major_count):
            mask = sum(1 << c for c in major)
            permitted = sum(all(mask & bad for bad in triples)
                            for triples in nonsingular_profiles.values())
            possibilities[permitted] += 1
        major_masks[major_count] = possibilities
    corrected_masks = {}
    for major_count in (5, 6):
        for extra_rank_four in (False, True) if major_count == 5 else (False,):
            possibilities = Counter()
            for major in combinations(CHARACTERS, major_count):
                mask = sum(1 << c for c in major)
                for high in major if extra_rank_four else (0,):
                    high_mask = 1 << high
                    permitted = sum(all((mask & bad).bit_count() >= 2 or high_mask & bad
                                        for bad in triples)
                                    for triples in nonsingular_profiles.values())
                    possibilities[permitted] += 1
            corrected_masks[f"{major_count}/{int(extra_rank_four)}"] = possibilities
    result = dict(templates=sum(histogram.values()), minimum_exception_histogram=histogram,
                  all_active_nonsingular_histogram=robust_histogram,
                  obstruction_count_histogram=obstruction_count,
                  nonsingular_templates_per_major_mask=major_masks,
                  corrected_templates_per_rank_profile=corrected_masks,
                  near_clean_nullity_and_correction_histogram={
                      f"{nullity}/{cost}": count
                      for (nullity, cost), count in sorted(near_clean_costs.items())
                  },
                  one_witness_per_minimum=witnesses)
    out = Path(__file__).with_name("cycles.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print({k: v for k, v in result.items() if k != "one_witness_per_minimum"})


if __name__ == "__main__":
    main()

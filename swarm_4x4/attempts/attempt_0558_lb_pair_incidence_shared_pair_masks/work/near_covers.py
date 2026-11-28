"""Scan size-17 covers of hyperplanes and their common-support constraints."""
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import sys

from tight_covers import bits, covers_at_most, forms, graphs, rank


def inspect(key, size, edges):
    matrices = forms(size, edges)
    full = (1 << size) - 1
    sources = {}
    for normal in range(1, 16):
        selectors = [f for f in range(1, 16) if (normal & f).bit_count() % 2 == 0]
        # Any basis of the hyperplane gives the same union of supports.
        basis = []
        for f in selectors:
            if rank(basis + [f]) > len(basis):
                basis.append(f)
        assert len(basis) == 3
        for cover in covers_at_most(full, [matrices[f] for f in basis], 17):
            if cover.bit_count() == 16:
                padded = [cover | (1 << i) for i in bits(full ^ cover)]
            else:
                assert cover.bit_count() == 17
                padded = [cover]
            for expanded in padded:
                sources.setdefault(expanded, set()).add(normal)

    @lru_cache(None)
    def min_row_rank(cover_union):
        return min(rank(rows[i] for i in bits(full ^ cover_union)) for rows in matrices[1:])

    bad_single = [cover for cover in sources if min_row_rank(cover) < 15]
    links = 0
    bad_pairs = []
    for first, second in combinations(sources, 2):
        union = first | second
        if union.bit_count() <= 19:
            links += 1
            if min_row_rank(union) < 14:
                bad_pairs.append([first, second, min_row_rank(union)])
    return {"graph": key, "covers": len(sources), "links": links,
            "bad_single": len(bad_single), "bad_pairs": len(bad_pairs),
            "single_example": bad_single[:1], "pair_example": bad_pairs[:1]}


if __name__ == "__main__":
    results = []
    for graph in graphs(Path(sys.argv[1])):
        result = inspect(*graph)
        results.append(result)
        print(json.dumps(result), flush=True)
    Path(__file__).with_name("near_covers.json").write_text(json.dumps(results, indent=2) + "\n")

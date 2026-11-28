"""Count size-17 covers on the six nonclassical survivors of the tight scan."""
from itertools import combinations
from pathlib import Path
import sys

from tight_covers import bits, covers_at_most, forms, graphs, multiply

archive = Path(sys.argv[1])
for key, size, edges in graphs(archive):
    if key in (0, 7):
        continue
    matrices = forms(size, edges)
    full = (1 << size) - 1
    counts = set()
    pairs = []
    for first, second in combinations(range(1, 16), 2):
        ratio = next(x for x in range(1, 16) if multiply(x, first) == second)
        if multiply(multiply(ratio, ratio), ratio) == 1:
            continue
        covers = covers_at_most(full, [matrices[first], matrices[second]], 17)
        if covers:
            # These graphs have no size-16 cover in this family.
            assert all(cover.bit_count() == 17 for cover in covers)
            counts.update(covers)
            pairs.append((first, second, len(covers)))
    witness = list(bits(min(counts))) if counts else None
    print(key, len(counts), len(pairs), pairs, witness)

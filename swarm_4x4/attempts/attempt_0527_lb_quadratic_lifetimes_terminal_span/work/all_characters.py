"""Direct 4x4 block rank census for each observed seven-unopened set."""
from collections import Counter
from pathlib import Path
import sys

from unopened_completion import build, rank


def seven_sets(path):
    _, _, args, _, _, _, _ = build(path)
    original = set(range(32))
    placements = {}
    for gate, sources in args.items():
        original.difference_update(-v - 1 for v, _ in sources if v < 0)
        if len(original) == 7:
            placements.setdefault(tuple(sorted(original)), gate)
    return placements


def census(path):
    placements = seven_sets(path)
    masks = []
    for unborn in placements:
        left = [[i for i in range(4) if 4*i + k in unborn] for k in range(4)]
        right = [sum(1 << j for j in range(4) if 16 + 4*k + j in unborn)
                 for k in range(4)]
        masks.append((left, right))
    histograms = [Counter() for _ in placements]
    for tag in range(1 << 16):
        rows = [(tag >> (4*i)) & 15 for i in range(4)]
        if rank(rows) != 4:
            continue
        for (left, right), histogram in zip(masks, histograms):
            internal = sum(rank(rows[i] & column_mask for i in row_ids)
                           for row_ids, column_mask in zip(left, right))
            histogram[7 - internal] += 1
    for (unborn, gate), histogram in zip(placements.items(), histograms):
        assert histogram.total() == 20160
        print(path.name, gate, unborn, dict(sorted(histogram.items())))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        census(Path(path))

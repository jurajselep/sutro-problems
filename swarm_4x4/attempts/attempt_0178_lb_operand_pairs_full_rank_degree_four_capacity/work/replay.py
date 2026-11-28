"""Exhaustively bound the U largest branch contributions for each local basis."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

def selected(character, tag):
    return (character & tag).bit_count() % 2

histogram = Counter()
for tags in combinations(range(1, 16), 4):
    degree = [sum(selected(f, t) for t in tags) for f in range(1, 16)]
    if min(degree) == 0:
        continue
    assert degree.count(4) == 1
    contributions = sorted((max(0, k-2) for k in degree), reverse=True)
    for u in range(16):
        assert sum(contributions[:u]) <= u + 1
    histogram[tuple(contributions)] += 1
assert sum(histogram.values()) == 840
result = [dict(bases=n, contributions=ar) for ar, n in histogram.items()]
Path(__file__).with_name("replay.json").write_text(json.dumps(result, indent=2) + "\n")

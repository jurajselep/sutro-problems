"""Replay the remaining local histogram with ordinary Python integers."""
import ast
import json
from collections import Counter
from pathlib import Path

work = Path(__file__).resolve().parents[1]
line, = (entry for entry in (work / "star-join/join.log").read_text().splitlines()
         if entry.startswith("positive (38"))
_, histogram = line.split(" [", 1)
stars = ast.literal_eval("[" + histogram)
multiplicity = Counter()
degree = Counter()
for tags, near_failures, count in stars:
    assert count > 0 and tags and all(0 < t < 16 for t in tags)
    assert near_failures == 0
    degree[len(tags)] += count
    for tag in tags:
        multiplicity[tag] += count

assert degree == {1: 16, 2: 30}
assert all(m % 2 == 0 for m in multiplicity.values())
assert sum(multiplicity.values()) == 2 * 38
high_mask = 624
inverse = (0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)
def visible(f, t):
    return (f & t).bit_count() % 2

for tags, _, _ in stars:
    if len(tags) == 1:
        assert any(all(not visible(f, tags[0]) or visible(inverse[f], ell)
                       for f in range(1, 16) if not (high_mask >> f) & 1)
                   for ell in range(16))

for f in range(1, 16):
    used = sum(n for tags, _, n in stars if any(visible(f, t) for t in tags))
    assert used == 32 + 2 * ((high_mask >> f) & 1)
    assert sum(n // 2 for t, n in multiplicity.items() if visible(f, t)) >= 16

record, = (r for r in json.loads((work / "version_join.json").read_text())
           if r["family"] == [38, 0, 46])
assert isinstance(record["joined"], dict)
assert tuple(record["row"]) in {
    tuple(map(int, line.split())) for line in (work / "base448.rows").read_text().splitlines()
}
print("Verified 46 local stars, 38 paired tag slots and all 15 visibility counts")
print("Checked exact family and tuple in the integer version lift and native cap-448 output")

"""Evaluate the annihilator branch of the four-major weighted cut."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

work = Path(__file__).resolve().parent
archive = next(work.parents[1].glob("attempt_0167*/work/replay.json"))
inverse = json.loads(archive.read_text())["inverse"]
points = range(1, 16)
codes = range(16)
def mask(predicate):
    return sum(1 << f for f in points if predicate(f))

seen = [mask(lambda f: (f & t).bit_count() % 2) for t in codes]
satisfied = [mask(lambda f: (inverse[f] & k).bit_count() % 2) for k in codes]
assert len(set(satisfied)) == 16
counts = Counter()
violations = []
for major in combinations(points, 4):
    high = sum(1 << f for f in major)
    tags = [t for t in points if any(seen[t] & ~(high | ok) == 0 for ok in satisfied)]
    dark = mask(lambda f: all(not (seen[t] >> f & 1) for t in tags))
    cut = mask(lambda f: sum(seen[t] >> f & 1 for t in tags) == 2)
    low = (cut | dark) & ~high
    if not dark:
        continue
    # Rank demand includes the extra unit of activity at each major character.
    # Compare the combined rank cut with the sum of the two isolated-cut caps.
    joint = cut | dark
    leaf_cap = max((joint & seen[t]).bit_count() for t in [0, *tags])
    pair_cap = max((joint & (a | b)).bit_count() for a in seen for b in seen)
    charge = 0
    for t in codes:
        for k, ok in enumerate(satisfied):
            fail = (seen[t] & ~(high | ok)).bit_count()
            weight = (joint & seen[t]).bit_count()
            charge = max(charge, (weight - leaf_cap + max(fail, 1) - 1) // max(fail, 1))
            if weight > leaf_cap + fail:
                violations.append(dict(major=major, tags=tags, dark=dark, cut=cut,
                                       tag=t, functional=k, weight=weight, cap=leaf_cap, failures=fail))
    counts[(len(tags), dark.bit_count(), cut.bit_count(), (joint & high).bit_count(),
            leaf_cap, pair_cap, charge)] += 1
(work / "counterexamples.json").write_text(json.dumps(violations, indent=2) + "\n")
print(sorted(counts.items()))
print("violations", len(violations))

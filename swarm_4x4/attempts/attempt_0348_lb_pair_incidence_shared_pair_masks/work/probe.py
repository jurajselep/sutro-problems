"""Exact four-major cut with per-leaf degree-one and degree-two visibility."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

WORK = Path(__file__).resolve().parent
ARCHIVE = next(WORK.parents[1].glob("attempt_0167*/work/replay.json"))
inverse = json.loads(ARCHIVE.read_text())["inverse"]
characters = range(1, 16)
codes = range(16)

def word(points):
    return sum(1 << f for f in points)

def parity(a, b):
    return (a & b).bit_count() % 2

seen = [word(f for f in characters if parity(f, t)) for t in codes]
satisfied = [word(f for f in characters if parity(inverse[f], k)) for k in codes]
assert len(set(satisfied)) == 16

def cases():
    for major in combinations(characters, 4):
        high = word(major)
        failed = [[s & ~(high | ok) for ok in satisfied] for s in seen]
        tags = [t for t in characters if 0 in failed[t]]
        cut = word(f for f in characters if sum(parity(f, t) for t in tags) == 2)
        # Only near characters can be charged by a cut failure.
        near = cut & ~high
        visibility = [(near & s).bit_count() for s in seen]
        leaf = max(visibility[t] for t in [0, *tags])
        pair = max((near & (a | b)).bit_count() for a, b in product(seen, repeat=2))
        yield major, tags, near, failed, visibility, leaf, pair

if __name__ == "__main__":
    violations = []
    profiles = Counter()
    margins = Counter()
    capped_margins = Counter()
    for major, tags, near, failed, visibility, leaf, pair in cases():
        profiles[len(tags), near.bit_count(), leaf, pair] += 1
        for t, k in product(codes, repeat=2):
            miss = failed[t][k]
            # Use a single charge for a leaf with any near-cut failure.
            # An outside-cut failure receives one unit per failed character.
            rhs = leaf + bool(miss & near) + (miss & ~near).bit_count()
            margin = visibility[t] - rhs
            on_cut = (miss & near).bit_count()
            capped_margin = visibility[t] - leaf - min(2, on_cut)
            capped_margins[capped_margin] += 1
            if visibility[t] > leaf:
                assert visibility[t] == leaf + 2 and on_cut >= 2
            margins[margin] += 1
            if margin > 0:
                violations.append(dict(major=major, tags=tags, near_cut=near,
                                       tag=t, functional=k, failed=miss,
                                       visibility=visibility[t], cap=leaf, rhs=rhs))
    (WORK / "counterexamples.json").write_text(json.dumps(violations, separators=(",", ":")) + "\n")
    print("profiles", sorted(profiles.items()))
    print("margins", sorted(margins.items()))
    print("capped margins", sorted(capped_margins.items()))
    assert max(capped_margins) == 0
    print("violations", len(violations), "first", violations[:1])

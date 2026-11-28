"""Check common failure charges for the four-major exactly-two cut."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
archive = next(HERE.parents[1].glob("attempt_0167*/work/replay.json"))
inverse = json.loads(archive.read_text())["inverse"]
chars = range(1, 16)
codes = range(16)


def mask(points):
    return sum(1 << f for f in points)


def support(bits):
    return [f for f in chars if bits >> f & 1]


def odd(x, y):
    return (x & y).bit_count() % 2


seen = [mask(f for f in chars if odd(f, t)) for t in codes]
success = [mask(f for f in chars if odd(inverse[f], k)) for k in codes]
assert len(set(success)) == 16

shapes = Counter()
witnesses = []
cases = 0
deletion_checks = 0
tight_deletions = 0
for major in combinations(chars, 4):
    major_mask = mask(major)
    eligible = [t for t in chars if any(not (~major_mask & seen[t] & ~ok) for ok in success)]
    cut = mask(f for f in chars if f not in major and sum(odd(f, t) for t in eligible) == 2)
    cap = max(((cut & seen[t]).bit_count() for t in eligible), default=0)
    pair_cap = max((cut & (a | b)).bit_count() for a in seen for b in seen)
    excess = []
    for t in codes:
        visible = (cut & seen[t]).bit_count()
        gap = visible - cap
        for k, ok in enumerate(success):
            cases += 1
            failure = cut & seen[t] & ~ok
            for drop in codes:
                retained = (failure & ~(1 << drop)).bit_count()
                deletion_checks += 1
                assert gap <= 2 * retained, (major, t, k, drop)
                if gap > 0 and gap == 2 * retained:
                    tight_deletions += 1
            if gap > 0:
                assert gap == 2 and failure.bit_count() >= 2
                excess.append((t, k, failure))
    if not excess:
        continue

    points = support(cut)
    exact = [(t, k, support(failure)) for t, k, failure in excess if failure.bit_count() == 2]
    exact_pairs = {tuple(pair) for _, _, pair in exact}
    assert exact_pairs == set(combinations(points, 2))
    # Every proper split leaves some pair unseparated once either side has two
    # points. All these exact-pair witnesses are retained, with their functionals.
    shapes[cut, cap, pair_cap] += 1
    witnesses.append(dict(major=major, eligible=eligible, cut=points, cap=cap,
                          exact_pair_witnesses=exact))

(HERE / "counterexamples.json").write_text(json.dumps(witnesses, separators=(",", ":")) + "\n")
print("inverse success masks", success)
print("leaf/functional cases", cases, "deletion checks", deletion_checks)
print("positive tight deletions", tight_deletions)
print("excess shapes (cut, leaf cap, pair cap)", sorted(shapes.items()))
print("no-split major sets", len(witnesses), "exact-pair witnesses",
      sum(len(w["exact_pair_witnesses"]) for w in witnesses))

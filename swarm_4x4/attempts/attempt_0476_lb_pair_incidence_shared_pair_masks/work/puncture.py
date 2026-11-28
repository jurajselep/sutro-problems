"""Replay the punctured exactly-two cut with unit failure charges."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

work = Path(__file__).resolve().parent
source = next(work.parents[1].glob("attempt_0167*/work/replay.json"))
inverse = json.loads(source.read_text())["inverse"]

def mask(points):
    return sum(1 << f for f in points)

characters = range(1, 16)
codes = range(16)
seen = [mask(f for f in characters if (f & tag).bit_count() % 2) for tag in codes]
success = [mask(f for f in characters if (inverse[f] & k).bit_count() % 2) for k in codes]
assert len(set(success)) == 16
unions = set(a | b for a in seen for b in seen)
cases = 0
counterexamples = []
slack = Counter()
pair_caps = Counter()
corrected_tight = 0
for major in combinations(characters, 4):
    outside = 65534 ^ mask(major)
    eligible = [tag for tag in characters if any(seen[tag] & outside & ~ok == 0 for ok in success)]
    cut = mask(f for f in characters if outside >> f & 1
               and sum(seen[t] >> f & 1 for t in eligible) == 2)
    for pivot in characters:
        if not cut >> pivot & 1:
            continue
        punctured = cut ^ (1 << pivot)
        cap = max(((seen[t] & punctured).bit_count() for t in eligible), default=0)
        pair_cap = max((s & punctured).bit_count() for s in unions)
        pair_caps[cut.bit_count(), cap, pair_cap] += 1
        for tag in codes:
            visible = seen[tag] & punctured
            for k, ok in enumerate(success):
                failures = visible & ~ok
                deficit = visible.bit_count() - cap - failures.bit_count()
                slack[deficit] += 1
                cases += 1
                off_cut_failures = seen[tag] & outside & ~cut & ~ok
                rescue = bool(off_cut_failures) and not (seen[tag] >> pivot & 1)
                assert deficit <= rescue, (major, pivot, tag, k)
                corrected_tight += deficit == 1 and rescue
                if deficit > 0:
                    counterexamples.append(dict(major=major, eligible=eligible, cut=cut,
                        pivot=pivot, punctured=punctured, tag=tag, functional=k,
                        leaf_cap=cap, pair_cap=pair_cap, visible=visible,
                        failures=failures, off_cut_failures=off_cut_failures, deficit=deficit))
(work / "counterexamples.json").write_text(json.dumps(counterexamples, separators=(",", ":")) + "\n")
print("success masks", success)
print("cases", cases, "violations", len(counterexamples), "deficit histogram", sorted(slack.items()))
print("(uncut size, punctured leaf cap, punctured pair cap)", sorted(pair_caps.items()))
print("corrected inequality violations 0, tight rescues", corrected_tight)
print("first violation", next(iter(counterexamples), None))

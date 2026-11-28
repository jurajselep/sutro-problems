"""Replay the four-major cut using the archived inverse coordinates."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

work = Path(__file__).resolve().parent
archive = next(work.parents[1].glob('attempt_0167*/work/replay.json'))
inverse = json.loads(archive.read_text())['inverse']


def visible(a, b):
    return (a & b).bit_count() % 2


characters = range(1, 16)
codes = range(16)
seen = [sum(1 << f for f in characters if visible(f, t)) for t in codes]
functional = [sum(1 << f for f in characters if visible(l, inverse[f])) for l in codes]
pair_masks = set(a | b for a in seen for b in seen)
annihilator_count = 0
full_span_sets = []
checked = 0
unrestricted = []
half_charge = []
for major in combinations(characters, 4):
    mask = sum(1 << f for f in major)
    tags = [t for t in characters if any(seen[t] & ~(mask | ok) == 0 for ok in functional)]
    cut = sum(1 << f for f in characters if sum(visible(f, t) for t in tags) == 2)
    annihilators = [f for f in characters if all(not visible(f, t) for t in tags)]
    if annihilators:
        annihilator_count += 1
    else:
        assert len(tags) == 5 and cut.bit_count() == 10 and cut & mask == 0
        assert max((cut & p).bit_count() for p in pair_masks) == 9
        full_span_sets.append(dict(major=major, tags=tags, cut=cut))
    for t in codes:
        weight = (cut & seen[t]).bit_count()
        for l, ok in enumerate(functional):
            checked += 1
            failures = cut & seen[t] & ~ok
            count = failures.bit_count()
            violates = weight > 4 + count
            violates_half = not annihilators and 2 * weight > 8 + count
            if violates or violates_half:
                entry = dict(major=major, tags=tags, cut=cut, tag=t, functional=l,
                             cut_failures=failures, visibility=weight, annihilators=annihilators)
                if violates:
                    unrestricted.append(entry)
                if violates_half:
                    half_charge.append(entry)

assert all(entry['annihilators'] for entry in unrestricted)
summary = dict(combinations_checked=checked, annihilator_sets=annihilator_count,
               full_span_sets=full_span_sets, inverse_functional_masks=functional,
               unrestricted_counterexamples=len(unrestricted),
               half_charge_counterexamples=len(half_charge))
(work / 'probe.json').write_text(json.dumps(summary, indent=2) + '\n')
(work / 'counterexamples.json').write_text(json.dumps(
    dict(unrestricted=unrestricted, full_span_half_charge=half_charge),
    separators=(',', ':')) + '\n')
print({key: len(val) if isinstance(val, list) else val for key, val in summary.items()})

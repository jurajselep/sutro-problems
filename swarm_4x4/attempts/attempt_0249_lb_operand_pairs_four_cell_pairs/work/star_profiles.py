from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import json

characters = range(1, 16)
caps = {}
profiles = Counter()
for tags in combinations_with_replacement(range(16), 4):
    degrees = [sum((f & t).bit_count() % 2 for t in tags) for f in characters]
    loss = degrees.count(0)
    profile = tuple(degrees.count(k) for k in range(5))
    profiles[profile] += 1
    entries = caps.setdefault(loss, [0] * 16)
    branches = sorted((max(d - 2, 0) for d in degrees), reverse=True)
    for u in range(16):
        entries[u] = max(entries[u], sum(branches[:u]))
assert caps[0] == [0, 2, 3, 4, 5, 6] + [6] * 10
assert set(caps) == {0, 1, 3, 7, 15}
print(json.dumps(caps, sort_keys=True))
Path(__file__).with_name('profiles.json').write_text(json.dumps({
    'caps_by_exact_visibility_loss': caps,
    'histograms': [{'degrees_0_through_4': h, 'tag_multisets': n} for h,n in sorted(profiles.items())],
    'rank_three_counterexample': {'tags': [1,2,3,4], 'note': 'dependent, but no character hits all four'},
    'rank_three_double_hit': {'tags': [1,1,2,4], 'characters': [7,15], 'branch': 4},
}, indent=2) + '\n')

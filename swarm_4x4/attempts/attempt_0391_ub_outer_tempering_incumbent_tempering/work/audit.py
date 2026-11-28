"""Score every native emission, and check that every archived edge has a witness."""
import sys
from collections import Counter
from pathlib import Path

from refine import open_text, score_4x4

prefix = Path(sys.argv[1])

def audit(suffix, score_index):
    counts = Counter()
    ids = {}
    with open_text(prefix.with_suffix(suffix)) as records:
        for header in records:
            if not header.strip():
                continue
            fields = header.split()
            lines = []
            for line in records:
                if line == 'END\n':
                    break
                lines.append(line)
            score = score_4x4(''.join(lines))
            assert score == int(fields[score_index]), (fields, score)
            counts[score] += 1
            if suffix == '.irs':
                ids[int(fields[0])] = (int(fields[1]), score)
    print(suffix, dict(sorted(counts.items())), flush=True)
    return ids

states = audit('.irs', 2)
audit('.near', 1)
costs = {}
reachable = {0}
edges = Counter()
with open_text(prefix.with_suffix('.tsv')) as stream:
    rows = stream.readlines()
for line in rows:
    a, b, label, *_ = line.split('\t')
    a, b = int(a), int(b)
    assert a in states and b in states
    assert states[a][1] == 665
    if b not in costs:
        assert a in reachable
        reachable.add(b)
        costs[b] = a
    edges[label] += 1
assert set(states) == reachable
print('edges', dict(edges), 'arithmetic orders', len({v for v, _ in states.values()}))

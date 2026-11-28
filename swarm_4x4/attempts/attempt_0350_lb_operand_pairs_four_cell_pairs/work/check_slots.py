"""Independent arithmetic and copy-residency checks for the row-173 witness."""
from collections import Counter
import json

from slot_probe import HERE

path = HERE / "row-173-pair-OPTIMAL-0.json"
data = json.loads(path.read_text())
counts = Counter()
reads = Counter()
linear_reads = Counter()
mem = {a: 1 << (a-1) for a in range(1, 33)}
once_cheap = {t: set() for t in (4, 9)}
lost = {t: set() for t in (4, 9)}
for stage in range(len(data['ops'])+1):
    for t in (4, 9):
        current = {v for a, v in mem.items() if a <= t}
        lost[t].update(once_cheap[t] - current)
        once_cheap[t].update(current)
    for v, (at, a), multiplicity, claimed in data['solution'][3]:
        if at == stage:
            assert not claimed and mem[a] == v
            assert all(v not in lost[t] for t in (4, 9))
            for t in (4, 9):
                reads[t] += multiplicity * (a > t)
            counts[v] += multiplicity
    if stage == len(data['ops']):
        break
    op, dst, *srcs = data['ops'][stage]
    if op == 'cancel':
        v = data['masks'][srcs[0]]
    else:
        for t in (0, 1, 4):
            linear_reads[t] += sum(a > t for a in srcs)
        v = mem[srcs[0]] if op == 'copy' else mem[srcs[0]] ^ mem[srcs[1]]
    mem[dst] = v

row = data['row']
assert [linear_reads[t] for t in (0, 1, 4)] == row[1:4]
assert reads[4] == row[4] and reads[9] <= row[10] - 31
assert len(counts) == data['distinct'] == 48
assert sum(counts.values()) == 74 and max(counts.values()) == 3
for x in range(32):
    assert sum(n for v, n in counts.items() if (v >> x) & 1) >= 4
    for y in range(x):
        assert sum(n for v, n in counts.items() if ((v >> x) ^ (v >> y)) & 1) >= 4
print(path.name, '74 ports, 48 directions, 528 contraction demands, zero debits')

"""Check the cap-443 scalar join and measure the omitted field constraint."""
from collections import Counter
import json
from pathlib import Path

from probe import multiply

def field_rank(rows):
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = next(b for b in range(1, 16) if multiply(rows[rank][col], b) == 1)
        rows[rank] = [multiply(scale, a) for a in rows[rank]]
        for i in range(rank + 1, len(rows)):
            scale = rows[i][col]
            if scale:
                rows[i] = [a ^ multiply(scale, b) for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank

def expanded_rank(directions, edges):
    rows = [[0] * 32 for _ in range(32)]
    for u, v, tag in edges:
        weight = 0
        for i, coefficient in enumerate((9, 4, 2, 1)):
            if tag >> i & 1:
                weight ^= coefficient
        x, y = directions[u], directions[v]
        for i in range(32):
            for j in range(32):
                if ((x >> i & y >> j) ^ (x >> j & y >> i)) & 1:
                    rows[i][j] ^= weight
    return field_rank(rows)

matches = Counter()
for line in Path('work/rows443').read_text().splitlines():
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, line.split())
    assert c == 0 and 31 + t0 + n1 + n4 + m4 + q4 + p + q1 + e4 + r9 + r16 + r25 == 443
    lower = 120 - 2*p
    upper = min((n0 + m4 + 36 + 2*d)//2, (n0 + r9 + c + 10 + 2*d)//2,
                4 + m4 + n1 + d, r9 + c + n1 + d - 22)
    assert lower == upper
    matches[p, lower] += 1

assert matches == {(35, 50): 9, (36, 48): 9}
print('Cap-443 exact product and direction counts:', sorted(matches.items()))
for p, filename in ((35, 'witness.json'), (36, 'witness36.json')):
    data = json.loads((Path('work') / filename).read_text())
    assert len(data['edges']) == p
    assert (p, len(data['directions'])) in matches
    print(f'P={p}: GF(16) specialization rank {expanded_rank(data["directions"], data["edges"])}')

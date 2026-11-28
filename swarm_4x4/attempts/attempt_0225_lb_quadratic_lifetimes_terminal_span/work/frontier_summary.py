"""Intersect the local aggregate rows with the cached native character groups."""
from collections import Counter
import json
from pathlib import Path
import sys

work = Path(__file__).resolve().parent
swarm = work.parents[2]
sys.path.insert(0, str(swarm))
from scripts.operand_groups import strict_groups

frontier_path = next((swarm / 'attempts').glob('attempt_0219_*/work/frontier.json'))
cap = json.loads(frontier_path.read_text())['caps'][0]
rows = [tuple(map(int, line.split())) for line in (work / 'frontier448.txt').read_text().splitlines()]
fits = {(g['frequent'],g['products'],g['distinct_min'],g['distinct_max'])
        for g in cap['groups'] if g['surviving_directions']}
survivors = []
for row in rows:
    group, = strict_groups([row], frequent_surplus=True, small_product_visibility=True)
    key = tuple(group[k] for k in ('frequent','products','distinct_min','distinct_max'))
    if key in fits:
        survivors.append(row)
assert len(survivors) == cap['surviving_rows']
print('survivors', len(survivors), 'of', len(rows))
print('joint (R16,R25,Q4)', sorted(Counter((r[11], r[12], r[5]) for r in survivors).items()))
print('R25 floors', {i: sum(r[12]>=i for r in survivors) for i in range(10,14)})
print('columns: c n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25 d')
for row in survivors:
    print(*row)

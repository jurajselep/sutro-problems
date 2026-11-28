"""Compare the old and new scalar tests on the archived cap-448 directions.

The counts concern the full-span four-major branch only. They are optimistic
degree profiles, with no constraints from the annihilator or other major branches.
"""
from collections import Counter
import json
from pathlib import Path

work = Path(__file__).resolve().parent
archive = next(work.parents[1].glob('attempt_0219*/work/frontier.json'))
frontier = json.loads(archive.read_text())
groups = next(row['groups'] for row in frontier['caps'] if row['cap'] == 448)
triples = sorted({(g['products'], d, g['frequent'])
                  for g in groups for d in g['surviving_directions']})


def profiles(remaining, budget, minimum=3):
    yield ()
    for degree in range(minimum, remaining + 2):
        loss = 4 + 4*degree - (16 - (1 << (4 - min(degree, 4))))
        if loss > budget:
            break
        for rest in profiles(remaining - degree + 1, budget - loss, degree):
            yield (degree, *rest)


records = []
for p, d, c in triples:
    gross = 4*d + 8*p - 480 - 8
    extras = 2*p - d
    counts = Counter()
    excluded = []
    for degrees in profiles(extras, gross):
        if sum(k >= 4 for k in degrees) < c:
            continue
        n = extras - sum(k - 2 for k in degrees)
        b = extras - n
        if len(degrees) > n or n > d:
            continue
        loss = sum(4 + 4*k - (16 - (1 << (4 - min(k, 4)))) for k in degrees)
        for u in range(min(11, gross-loss)+1):
            if not degrees and u == 0 and 320 > 4*d+5*n:
                continue
            counts['old'] += 1
            if 320 > 4*d+5*n+b+(1+b)*min(10,u):
                excluded.append(dict(degrees=degrees, N=n, B=b, U=u))
            else:
                counts['new'] += 1
    records.append(dict(P=p, D=d, frequent=c, old=counts['old'], new=counts['new'],
                        excluded=excluded))
(work / 'screen.json').write_text(json.dumps(records, indent=2) + '\n')
print([(r['P'],r['D'],r['frequent'],r['old'],r['new']) for r in records])

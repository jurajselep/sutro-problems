from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ATTEMPTS = HERE.parent.parent

def direction_groups(row):
    c, n, n1, _, m, _, _, p, _, _, r9, _, _, d = row
    low = max(120+c+(c+3)//4, 121 if p < 40 else 120)
    if p <= 38 or 4*p < 152+3*c+(c+3)//4:
        low = max(low, 122+c+c//4)
    high = min(min((n+b+32+2*d)//2, b+n1+d) for b in (4+m, r9+c-22))
    return c, p, low-2*p, high

def test(row, distinct):
    c, n, n1, _, m, _, _, p, _, _, r9, _, _, d = row
    best = 1000
    for clean in range(33):
        mass = 4*distinct + 8*p
        if 480+5*clean > mass:
            continue
        if (p <= 38 or 4*p < 152+3*clean+(clean+3)//4) and 485+5*clean > mass:
            continue
        for mixed in range(n+1):
            reserve = (33-clean+mixed)//2
            cancel = min(d, (1 << mixed)-1)
            best = min(best, max(distinct+reserve-(4+m+n+cancel), reserve-n, 0))
    return best

def read():
    receipt = json.loads(next(ATTEMPTS.glob('attempt_0611_*/work/frontier.json')).read_text())['caps'][0]
    body = (HERE/'rows449.txt').read_bytes()
    assert sha256(body).hexdigest() == receipt['rows_sha256']
    rows = [tuple(map(int, line.split())) for line in body.splitlines()]
    group_counts = Counter(map(direction_groups, rows))
    admitted = {}
    for g in receipt['groups']:
        key = tuple(g[k] for k in ('frequent','products','distinct_min','distinct_max'))
        assert group_counts.pop(key) == g['rows']
        admitted[key] = g['surviving_directions']
    assert not group_counts
    return [(i, row, admitted[direction_groups(row)]) for i, row in enumerate(rows)
            if admitted[direction_groups(row)]]

if __name__ == '__main__':
    rows = read()
    assert len(rows) == 481
    outcomes = [(i, D, test(row,D)) for i,row,ds in rows for D in ds]
    print(len(outcomes), Counter(v for _,_,v in outcomes))
    print('row survivors',len({i for i,_,v in outcomes if v==0}))
    body = (HERE/'rows449.txt').read_text()
    full = Counter()
    for line in body.splitlines():
        row = tuple(map(int, line.split()))
        _, products, lower, upper = direction_groups(row)
        supply = 4 + row[1] + row[4] + row[-1]
        for distinct in range(lower, upper+1):
            slack = 30*supply + 26*products - 1920 - 22*distinct
            full['assignments'] += 1
            full['base survivors'] += slack >= 0
            full['small-product survivors'] += slack >= (10 if products <= 38 else 0)
    print(dict(full))
    assert full == {'assignments': 5397, 'base survivors':12, 'small-product survivors':0}

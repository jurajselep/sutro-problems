"""Test each integer row using its whole allowed range of physical endpoint counts."""
import json
import subprocess
import sys
from collections import Counter
from functools import cache
from pathlib import Path

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(WORK.parents[2] / 'scripts'))
from benchmark_joint_reserve import frontier_rows, strict_groups


@cache
def possibilities(products, directions, frequent):
    data = subprocess.check_output([WORK / 'frontier', *map(str, (products, directions, frequent))])
    return json.loads(data)['survivors']


def investigate(cap):
    rows = frontier_rows(cap, rank_loss=True, rounded_covers=True, strict_incidence=True,
                         frequent_surplus=True, small_product_visibility=True)
    tested = Counter()
    for group in strict_groups(rows, frequent_surplus=True):
        p, c = group['products'], group['frequent']
        lower = group['distinct_min']
        if p <= 38:
            lower = max(lower, (485 + 5*c + 3)//4 - 2*p)
        survivors = tuple(d for d in range(lower, group['distinct_max']+1) if possibilities(p,d,c))
        tested[p,c,survivors] += group['rows']
    return dict(cap=cap, prior_rows=len(rows), surviving_rows=sum(n for (_,_,ds),n in tested.items() if ds),
                groups=[dict(products=p,frequent=c,possible_directions=ds,rows=n)
                        for (p,c,ds),n in sorted(tested.items())])


if __name__ == '__main__':
    out = {}
    for cap in map(int,sys.argv[1:]):
        out[cap] = investigate(cap)
        print(cap,out[cap]['prior_rows'],out[cap]['surviving_rows'],flush=True)
        (WORK/'caps.json').write_text(json.dumps(out,indent=2)+'\n')

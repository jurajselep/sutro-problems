"""Replay the three tight count classes against a single spend at each cut."""
from pathlib import Path
import re

rows_file = next(Path("..").glob("attempt_0224*/work/selected448.txt"))
rows = [tuple(map(int, line.split())) for line in rows_file.read_text().splitlines()]
required = {}
for q in {row[5] for row in rows}:
    log = Path(f"work/boundary_{q}.log").read_text()
    assert "feasible=1" in log
    required[q] = int(re.search(r"W=(\d+)", log).group(1))
assert all(n4+m4>=required[q] for _,_,_,n4,m4,q,*_ in rows)
print(f"{len(rows)}/{len(rows)} frontier rows admit jointly consistent boundary spends")
for q in sorted(required):
    budgets = sorted(n+m for _,_,_,n,m,q4,*_ in rows if q4==q)
    print(f"Q4={q} tight replay W={required[q]} frontier W={budgets}")

from functools import lru_cache
from itertools import combinations, product

rectangles = [
    (sum(cols << (4*r) for r in range(4) if rows & (1 << r)),
     4*(rows.bit_count()+cols.bit_count()))
    for rows in range(16) for cols in range(16)
]

@lru_cache(None)
def need(mask, q, prefix=False):
    return min(max(0, dim+debt-4-q)
               for rect, dim in rectangles
               if (debt := (mask & ~rect).bit_count()) <= (0 if prefix else 4+q))

for q, budget in sorted(required.items()):
    log = Path(f"work/boundary_{q}.log").read_text()
    gaps, order, spend = [list(map(int, group.split())) for group in
                         re.search(r"gaps ([\d ]+) writes ([\d ]+) cumulative ([\d ]+)", log).groups()]
    assert sorted(order) == list(range(16))
    assert len(gaps)==q and len(spend)==32
    assert sorted(spend)==spend and spend[-1]<=budget
    masks = [0]
    for output in order:
        masks.append(masks[-1] | (1 << output))

    def frozen(n):
        return masks[n] ^ masks[12] if n>12 else 0

    strongest = []
    for a, b in combinations(range(1,17),2):
        for side_a, side_b in product(range(2),repeat=2):
            x, y = 2*(a-1)+side_a, 2*(b-1)+side_b
            qx, qy = (sum(g<=n for g in gaps) for n in (x,y))
            done_a, done_b = a-1+side_a, b-1+side_b
            credit = done_b + (side_b==0 and 2*b-1 not in gaps)
            prefix = need(masks[a],0,True)
            middle = need((masks[credit] ^ masks[done_a]) | frozen(credit),qy-qx)
            tail = need((masks[16] ^ masks[done_b]) | frozen(done_b),q-qy)
            assert prefix <= spend[x]
            assert middle <= spend[y]-spend[x]
            assert tail <= budget-spend[y]
            strongest.append((prefix+middle+tail,a,b,side_a,side_b))
    peak = max(s[0] for s in strongest)
    print(f"Q4={q} checked {len(strongest)} before/after pairs, "
          f"largest pair floor {peak}, cuts {[s[1:] for s in strongest if s[0]==peak][:6]}")

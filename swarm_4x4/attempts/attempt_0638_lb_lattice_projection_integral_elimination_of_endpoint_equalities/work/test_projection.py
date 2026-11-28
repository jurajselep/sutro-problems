from project import project,Infeasible,w
from itertools import product
from random import Random
import json
rng=Random(638);checked=0;infeasible=0;solutions=0
def fits(rows,vals):
    for l,h,terms in rows:
        s=sum(a*vals[j] for j,a in terms.items())
        if (l is not None and s<l) or (h is not None and s>h):return False
    return True
for trial in range(1600):
    n=rng.randint(1,5);box=[(rng.randint(-2,0),rng.randint(1,2)) for _ in range(n)]
    rows=[]
    for _ in range(rng.randint(1,8)):
        coeff={j:v for j in range(n) if (v:=rng.randint(-3,3))}
        l=rng.randint(-5,5);h=rng.randint(l,7);k=rng.randrange(5)
        rows.append((None if k==0 else l,None if k==1 else l if k>2 else h,coeff))
    points=lambda b:product(*(range(l,h+1) for l,h in b))
    expected={v for v in points(box) if fits(rows,v)}
    try:reduced,small,cols,steps=project(rows,box,trial%2)
    except Infeasible:assert not expected;infeasible+=1;continue
    actual=set()
    for v in points(small):
        if not fits(reduced,v):continue
        result=dict(zip(cols,v))
        for pivot,k,a in reversed(steps):result[pivot]=k+sum(m*result[j] for j,m in a)
        actual.add(tuple(result[j] for j in range(n)))
    assert expected==actual;solutions+=len(expected);checked+=1
res=dict(instances=checked+infeasible,rejected_early=infeasible,feasible_points=solutions)
(w/'projection-tests.json').write_text(json.dumps(res)+'\n');print(res)

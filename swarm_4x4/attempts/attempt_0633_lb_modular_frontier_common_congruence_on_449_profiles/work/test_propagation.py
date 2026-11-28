"""Compare interval/parity propagation and exported coordinate changes to exhaustive search."""
from itertools import product
from random import Random
from propagate import w,propagate
import json
rng=Random(633)
checked=0;assignments=0;excluded=0;surviving=0
for seed in range(2000):
    n=rng.randint(1,4);box=[]
    for _ in range(n):
        lo=rng.randint(-2,1);box.append([lo,rng.randint(lo,3)])
    equations=[]
    for _ in range(rng.randint(1,9)):
        coeff=[(j,v) for j in range(n) if (v:=rng.randint(-3,3))]
        lo=rng.randint(-6,4);hi=rng.randint(lo,7);kind=rng.randrange(4)
        equations.append((None if kind==0 else lo, None if kind==1 else lo if kind==2 else hi,coeff))
    exact=[]
    for x in product(*(range(lo,hi+1) for lo,hi in box)):
        ok=True
        for lo,hi,c in equations:
            s=sum(a*x[j] for j,a in c)
            if (lo is not None and s<lo) or (hi is not None and s>hi):ok=False;break
        if ok:exact.append(x)
    result=propagate(equations,box,True)
    if isinstance(result,dict):
        assert result['outcome']=='excluded' and not exact,(equations,box,exact);excluded+=1
    else:
        rows,domain,transform=result;surviving+=1
        for x in exact:
            y=[]
            for j,(a,b) in enumerate(domain):
                val,rem=divmod(x[j]-transform['offset'][j],transform['step'][j]);assert not rem and a<=val<=b;y.append(val)
            for lo,hi,terms in rows:
                s=sum(a*y[j] for j,a in terms.items())
                assert (lo is None or lo<=s) and (hi is None or s<=hi)
        assignments+=len(exact)
    checked+=1
result=dict(instances=checked,exclusions=excluded,retained_models=surviving,feasible_assignments_preserved=assignments)
(w/'tests.json').write_text(json.dumps(result)+'\n');print(result)

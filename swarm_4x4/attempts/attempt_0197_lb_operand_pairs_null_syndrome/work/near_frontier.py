"""Exact rational early rejection on the remaining 205 profiles of the first cost-449 family."""
import json,numpy as np
from scipy.optimize import linprog
from itertools import combinations
from fractions import Fraction
from math import lcm
from time import monotonic
from star_model import W,Q,V,F

def rejected(c,new_bound):
    _,_,_,h,u,spare,n1,n2,more=c
    assert not more and spare<=1
    near=[f for f in F if u>>f&1]
    rhs=(n1,n2,*(32+2*(h>>f&1)+(u>>f&1) for f in F),*(2 for f in near),*([-32]*len(near) if new_bound else []))
    cols=set()
    def push(k,s,m):
        seen=0
        for t in s:seen|=V[t]
        cols.add((int(k==1),int(k==2),*(seen>>f&1 for f in F),*(m>>f&1 for f in near),
           *(([2*(m>>f&1)-sum(V[t]>>f&1 for t in s) for f in near]) if new_bound else [])))
    for t in F:
        for l in range(16):
            fail=V[t]^Q[t,l]
            if not fail&~(h|u):push(1,(t,),fail&u)
    for i,j in combinations(F,2):
        v=V[i]|V[j]
        if any(not (Q[i,a]^Q[j,b]^v)&~(h|u) for a in range(16) for b in range(16)):
            push(2,(i,j),0)
    a=np.array(sorted(cols))
    bounds=[(-1,1)]*2+[(-1,0) if h>>f&1 else (-1,1) for f in F]+[(0,1)]*(len(rhs)-17)
    r=linprog(rhs,A_ub=-a,b_ub=np.zeros(len(a)),bounds=bounds)
    if r.fun>=-1e-7:return False
    y=[Fraction(float(x)).limit_denominator(10**6) for x in r.x]
    den=lcm(*(z.denominator for z in y));ints=[int(z*den) for z in y]
    assert all(b[0]<0 or x>=0 for x,b in zip(ints,bounds))
    assert all(b[1]>0 or x<=0 for x,b in zip(ints,bounds))
    assert all(sum(i*j for i,j in zip(c,ints))>=0 for c in cols)
    assert sum(i*j for i,j in zip(rhs,ints))<0
    return True
data=json.loads((W/'cap449_remaining.json').read_text())
start=monotonic()
first=extra=0;left=[]
for c in data:
    if rejected(c,False):first+=1
    elif rejected(c,True):extra+=1
    else:left.append(c)
(W/'cap449_final.json').write_text(json.dumps(left))
print(json.dumps(dict(initial=len(data),excluded_by_old_two_failures=first,additional_excluded_by_new_edge_bound=extra,
    remaining=len(left),elapsed_ms=int(1000*(monotonic()-start))),indent=2))

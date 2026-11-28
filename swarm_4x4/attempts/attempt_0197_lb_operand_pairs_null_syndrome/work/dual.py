from fractions import Fraction
from math import lcm,gcd
from functools import reduce
from scipy.optimize import linprog
import numpy as np
from star_model import *

def certificate(case):
    P,D,c,h,u,spare,n1,n2,more=case
    rhs=[n1,n2]+[32+2*(h>>f&1)-len(more) for f in F]
    def col(k,v):return (int(k==1),int(k==2),*(v>>f&1 for f in F))
    cols=set()
    for t in F:
        if any(not (Q[t,l]^V[t])&~h for l in range(16)):cols.add(col(1,V[t]))
    for t,s in combinations(F,2):
        v=V[t]|V[s]
        if any(not (Q[t,l]^Q[s,b]^v)&~h for l in range(16) for b in range(16)):cols.add(col(2,v))
    a=np.array(sorted(cols))
    result=linprog(rhs,A_ub=-a,b_ub=np.zeros(len(a)),bounds=(-1,1))
    if result.fun>-1e-7:return dict(h=h,infeasible=False)
    y=[Fraction(float(x)).limit_denominator(10000) for x in result.x]
    den=lcm(*(v.denominator for v in y)); ints=[int(v*den) for v in y]
    g=reduce(gcd,ints); ints=[v//g for v in ints]
    actual=sum(a*b for a,b in zip(ints,rhs))
    floor=min(sum(a*b for a,b in zip(ints,c)) for c in cols)
    assert actual<0<=floor
    return dict(h=h,infeasible=True,coefficients=ints,target=actual,min_allowed_star=floor)
for ln in (base/'paired.jsonl').read_text().splitlines():
    r=json.loads(ln)
    if r['status']=='OPTIMAL': print(json.dumps(certificate(r['case'])))

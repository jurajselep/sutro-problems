"""Probe the new (35,53,0) family at cost 449. Check duals with exact integers."""
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from fractions import Fraction
from math import lcm,gcd
from time import monotonic
from pathlib import Path
import numpy as np,json,sys
from scipy.optimize import linprog
from star_model import F, Q, V,vis,W,base
sys.path.insert(0,str(base))
from census import orbit,high_representative,mask
def basis(words):
    piv={}
    for w in words:
        while w and w.bit_length() in piv:w^=piv[w.bit_length()]
        if w:piv[w.bit_length()]=w
    return piv
def reduces_to_zero(x,piv):
    while x and x.bit_length() in piv:x^=piv[x.bit_length()]
    return not x
def subspaces():
    bases={0:()}
    for k in range(1,5):
        for ts in combinations(F,k):
            seen=reduce(int.__or__,(V[t] for t in ts),0)
            bases.setdefault(seen,ts)
    assert len(bases)==67
    return list(bases.items())
spaces=subspaces()
@cache
def options(h,u,k):
    sat=65534^(h|u)
    return [seen for seen,ts in spaces if len(ts)<=k and reduces_to_zero(seen&sat,basis(Q[t,a]&sat for t in ts for a in (1,2,4,8)))]
def assess(case,use_syndrome=True):
    p,d,c,h,u,spare,n1,n2,more=case
    kinds=[(1,n1),(2,n2),*Counter(more).items()]
    rhs=tuple(n for _,n in kinds)+tuple(32+(1 if u>>f&1 else 2 if h>>f&1 else 0) for f in F)
    cols=[tuple(int(j==i) for j in range(len(kinds)))+tuple(seen>>f&1 for f in F)
          for i,(k,n) in enumerate(kinds) for seen in (options(h,u,k) if use_syndrome else [seen for seen,ts in spaces if len(ts)<=k]) if n]
    size=len(kinds)
    # For lower bound coordinates (high), y must be nonpositive to upper-bound y·actual.
    r=linprog(rhs,A_ub=-np.array(cols),b_ub=np.zeros(len(cols)),
              bounds=[(-1,1)]*size+[(-1,0) if h>>f&1 else (-1,1) for f in F])
    if r.fun >= -1e-7:return False
    y=[Fraction(float(z)).limit_denominator(500000) for z in r.x]
    den=lcm(*(z.denominator for z in y));ints=[int(z*den) for z in y]
    assert all(ints[size+f-1]<=0 for f in F if h>>f&1)
    assert all(sum(a*b for a,b in zip(col,ints))>=0 for col in cols)
    assert sum(a*b for a,b in zip(rhs,ints))<0
    return True
def reps(path):
    for line in path.read_text().splitlines()[:-1]:
        p,d,c,h,nu,s,l,j,more=line.split(None,8)
        p,d,c,h,nu,s,l,j=map(int,(p,d,c,h,nu,s,l,j))
        if h!=high_representative(h):continue
        for uu in combinations([f for f in F if not (h>>f&1)],nu):
            u=mask(uu)
            if orbit(h,u)==(h,u):
                yield p,d,c,h,u,s,l,j,tuple(json.loads(more))
if __name__=='__main__':
    t=monotonic();stats=Counter();alive=[];base_kills=0
    path=W/'cap449_35_53_profiles.txt'
    for case in reps(path):
        k=(case[3].bit_count(),case[4].bit_count())
        basebad=assess(case,False);base_kills+=int(basebad)
        bad=basebad or assess(case);stats[k+(int(bad),)]+=1
        if not bad:alive.append(case)
    (W/"cap449_remaining.json").write_text(json.dumps(alive))
    print(json.dumps(dict(without_star_parity=base_kills,additional_excluded=sum(n for (h,u,b),n in stats.items() if b)-base_kills,family=[35,53,0],input=path.name,distinct_orbits=sum(stats.values()),excluded_by_exact_rational_local_subspace_bound=sum(n for (h,u,b),n in stats.items() if b),remaining=len(alive),first_remaining=alive[:2],strata={str(k):v for k,v in sorted(stats.items())},elapsed_ms=int(1000*(monotonic()-t))),indent=2))

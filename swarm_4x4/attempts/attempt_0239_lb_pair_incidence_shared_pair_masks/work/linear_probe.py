"""Screen the high-major controls using the individual support floors.
The LP allows arbitrary independent stars and a global near-failure allowance.
"""
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
w=Path(__file__).resolve().parent
inv=json.loads(next(w.parents[1].glob('attempt_0167*/work/replay.json')).read_text())['inverse']
F=range(1,16)
s=[sum(1<<f for f in F if (f&t).bit_count()%2) for t in range(16)]
ok=[sum(1<<f for f in F if (l&inv[f]).bit_count()%2) for l in range(16)]
fail=[{a&~b for b in ok} for a in s]
def bits(mask):
    return [mask>>f&1 for f in F]
def masks(d):
    return sorted({int(np.bitwise_or.reduce(x)) for x in combinations_with_replacement(s,d)})
counts=Counter()
witnesses={}
for H in (5,6):
    shapes = [(51,30,21,0,0,12-2*H)]
    if H==5:
        shapes += [(51,31,19,3,1,0),(52,34,17,4,2,1)]
    for hs in combinations(F,H):
        h=sum(1<<f for f in hs)
        leaf_cost=[min((x&~h).bit_count() for x in fail[t]) for t in range(16)]
        for D,L,N2,K,B,U in shapes:
            if U<0: continue
            # A star with more failures than the available number of near characters is impossible.
            cols=[(1,0,0,a,c) for a,c in zip(s,leaf_cost) if c<=U]
            cols += [(0,1,0,a,0) for a in masks(2)]
            if K: cols += [(0,0,1,a,0) for a in masks(K)]
            c=np.array([bits(a)+[f] for _,_,_,a,f in cols],dtype=float).T
            aeq=np.array([x[:3] for x in cols],dtype=float).T
            floor=32+2*np.array(bits(h))
            ub=32 + np.where(np.array(bits(h))==1, 2+U, min(1,U))
            # Actual U can be smaller, so credit no more than the available surplus.
            result=linprog(np.zeros(len(cols)), A_ub=np.vstack([-c[:15],c[:15],c[15:]]),
                b_ub=np.r_[-floor,ub,(2+B)*U], A_eq=aeq,b_eq=[L,N2,int(K>0)],bounds=(0,None), method='highs')
            counts[D,H,B,result.status]+=1
            if result.success:
                witnesses.setdefault(str((D,H,B)), dict(major=hs,stars=[(*col,float(x)) for col,x in zip(cols,result.x) if x>1e-7]))
    print(sorted(counts.items()),flush=True)
(w/'linear_witnesses.json').write_text(json.dumps(witnesses,indent=2)+'\n')

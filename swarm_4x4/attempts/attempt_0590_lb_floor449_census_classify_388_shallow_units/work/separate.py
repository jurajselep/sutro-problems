"""Use an LP to propose signed selector cuts. Remove a case only on exact integer verification."""
from functools import lru_cache
from fractions import Fraction
from math import gcd,lcm
from itertools import chain
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
import cuts

work=Path(__file__).resolve().parent
@lru_cache(None)
def setup(exc):
    e=[i for i in range(15) if exc>>i&1]
    lv=cuts.allowed(exc,cuts.leaves)
    pair=cuts.allowed(exc,cuts.pairs)
    br=sorted(cuts.branch)
    types=(lv,pair,br)
    # w (15), support maxima by degree (3), common threshold t, slacks for t−w_j.
    rows=[]
    for k,ms in enumerate(types):
        for m in ms:
            row=[(m>>i)&1 for i in range(15)]+[0]*(4+len(e))
            row[15+k]=-1;rows.append(row)
    for j,i in enumerate(e):
        row=[0]*(19+len(e));row[18]=1;row[i]=-1;row[19+j]=-1;rows.append(row)
    bounds=[(0,1) if i in e else (-1,1) for i in range(15)]+[(-15,15)]*3+[(-1,1)]+[(0,2)]*len(e)
    return types,e,np.array(rows),bounds

def exact(pr,exc,weights):
    P,C,D,B,Z,H,N=pr
    non=2*P-D-B;L=D-non-Z;wide=min(B,non)
    (lv,pair,br),e,*_=setup(exc)
    if not lv and L:return True
    assert min((weights[i] for i in e),default=0)>=0
    def score(mask):return sum(w for i,w in enumerate(weights) if mask>>i&1)
    def maximum(ms):return max(map(score,ms),default=0)
    upper=L*maximum(lv)+(non-wide)*maximum(pair)+wide*maximum(br)
    extra=sorted(weights[i] for i in e)
    lower=32*sum(weights)+sum(extra)+sum(extra[:H])
    return upper<lower

def separate(pr,exc):
    (lv,pair,br),e,A,bounds=setup(exc)
    P,C,D,B,Z,H,N=pr
    non=2*P-D-B;L=D-non-Z;wide=min(B,non)
    if not lv and L:return [0]*15
    obj=[-32-int(i in e) for i in range(15)]+[L,non-wide,wide,-H]+[1]*len(e)
    r=linprog(obj,A_ub=A,b_ub=np.zeros(len(A)),bounds=bounds,method='highs')
    assert r.success,r.message
    if r.fun>=-1e-6:return None
    floats=r.x[:15]
    qs=[Fraction(float(w)).limit_denominator(1000) for w in floats]
    den=lcm(*(w.denominator for w in qs))
    ws=[int(w*den) for w in qs]
    if exact(pr,exc,ws):return ws
    return None

if __name__=='__main__':
    for cap in (448,449):
        rows=json.loads((work/f'cuts{cap}.json').read_text())
        result=[]
        for row in rows:
            pr=row['profile'];kept=[];cert=[]
            for mask,orbit in row['reps']:
                w=separate(pr,mask)
                if w is None:kept.append([mask,orbit])
                else:
                    assert exact(pr,mask,w)
                    cert.append([mask,orbit,w])
            result.append(dict(profile=pr,remaining=kept,certificates=cert))
        (work/f'separators{cap}.json').write_text(json.dumps(result)+'\n')
        from collections import Counter
        print(cap,'profiles',sum(bool(x['remaining']) for x in result),'sets',sum(n for x in result for _,n in x['remaining']),'certificates',sum(len(x['certificates']) for x in result),flush=True)
        print(Counter(tuple(x['profile'][:3]) for x in result if x['remaining']),flush=True)

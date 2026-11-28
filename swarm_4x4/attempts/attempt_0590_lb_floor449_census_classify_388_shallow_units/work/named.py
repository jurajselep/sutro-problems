"""Separate fixed major/near assignments within each surviving exceptional-set orbit."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import comb,lcm
from pathlib import Path
from collections import Counter
import json
import numpy as np
from scipy.optimize import linprog
import cuts
from separate import setup

work=Path(__file__).resolve().parent
@lru_cache(None)
def refined(exc,nh):
    stabilizer=[p for p in cuts.perms if cuts.translate(p,exc)==exc]
    family={cuts.mask(s) for s in combinations([i+1 for i in range(15) if exc>>i&1],nh)}
    reps=[]
    while family:
        s=min(family);orbit={cuts.translate(p,s) for p in stabilizer};family-=orbit;reps.append((s,len(orbit)))
    return reps
@lru_cache(None)
def problem(exc):
    types,e,A,_=setup(exc)
    size=sum(map(len,types))
    return types,A[:size,:18]
def weight(pr,exc,hi):
    P,C,D,B,Z,H,N=pr
    num=2*P-D-B; leaf=D-num-Z;br=min(B,num)
    types,A=problem(exc)
    coeff=np.array([32+int(exc>>i&1)+int(hi>>i&1) for i in range(15)])
    bounds=[(0,1) if hi>>i&1 else (-1,1) for i in range(15)]+[(-15,15)]*3
    obj=np.r_[-coeff,[leaf,num-br,br]]
    ans=linprog(obj,A_ub=A,b_ub=np.zeros(len(A)),bounds=bounds,method='highs')
    assert ans.success,ans.message
    if ans.fun>=-1e-6:return None
    qs=[Fraction(float(x)).limit_denominator(10000) for x in ans.x[:15]]
    den=lcm(*(x.denominator for x in qs));ws=[int(x*den) for x in qs]
    assert all(w>=0 or not hi>>i&1 for i,w in enumerate(ws))
    minimum=sum(int(x)*w for x,w in zip(coeff,ws))
    def value(v):return sum(w for i,w in enumerate(ws) if v>>i&1)
    bound=sum(n*max(map(value,ms),default=0) for n,ms in zip([leaf,num-br,br],types))
    return ws if minimum>bound else None
if __name__=='__main__':
    (work/'named449.jsonl').write_text('')
    out=[]
    for row in json.loads((work/'separators449.json').read_text()):
        pr=row['profile'];keep=[];cs=[];tested=0
        for exc,orb in row['remaining']:
            for hi,n in refined(exc,pr[-2]):
                tested+=orb*n
                w=weight(pr,exc,hi)
                if w is None:keep.append([exc,hi,orb*n])
                else:cs.append([exc,hi,orb*n,w])
        assert tested==sum(n*comb(sum(pr[-2:]),pr[-2]) for _,n in row['remaining'])
        out.append(dict(profile=pr,tested=tested,remaining=keep,certificates=cs))
        with (work/'named449.jsonl').open('a') as f:f.write(json.dumps(out[-1])+'\n')
    print('profiles',sum(bool(x['remaining']) for x in out),'assignments',sum(n for x in out for _,_,n in x['remaining']),'tested',sum(x['tested'] for x in out),'certificates',sum(len(x['certificates']) for x in out))
    print(Counter(tuple(x['profile'][:3]) for x in out if x['remaining']))

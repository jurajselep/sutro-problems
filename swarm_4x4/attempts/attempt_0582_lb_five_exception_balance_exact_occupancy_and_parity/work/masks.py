from pathlib import Path
from itertools import combinations
import json,sys
import numpy as np
from scipy.optimize import linprog
w=Path(__file__).resolve().parent
sys.path.insert(0,str(next(w.parents[1].glob('attempt_0567*/work'))))
from cover import permutations,types
perms=permutations()
seen=set(); result=[]
for exc in combinations(range(1,16),5):
    if exc in seen:continue
    orbit={tuple(sorted(q[s] for s in exc)) for q in perms}
    seen.update(orbit)
    labels, nodes=types(exc)
    cols=sorted({(int(j<0),mask) for i,j,mask in nodes if j<0 or mask.bit_count()==12})
    A=np.array([[1,leaf,*[mask>>s&1 for s in range(1,16)]] for leaf,mask in cols]).T
    eq=[0,1]+[s+1 for s in range(1,16) if s not in exc]
    var=[s+1 for s in exc]
    opts={}
    for name in ['ordinary','range','individual']:
        if name=='individual':
            feasible=0
            for near in combinations(exc,2):
                rhs=[46,16,*[32 if s not in exc else (33 if s in near else 34) for s in range(1,16)]]
                lp=linprog(np.zeros(len(cols)),A_eq=A,b_eq=rhs)
                assert lp.status in (0,2)
                feasible+=lp.success
            opts[name]=feasible;continue
        hi=np.vstack((A[var],-A[var])) if name=='range' else None
        rhs=[34]*5+[-33]*5 if hi is not None else None
        lp=linprog(np.zeros(len(cols)),A_eq=A[eq],b_eq=[46,16]+[32]*10,A_ub=hi,b_ub=rhs)
        assert lp.status in (0,2)
        opts[name]=lp.success
    result.append(dict(exc=exc,orbit=len(orbit),**opts))
(w/'masks.json').write_text(json.dumps(result))
print(len(result),'orbits',sum(r['orbit'] for r in result),'masks')
for n in ['ordinary','range','individual']:
    print(n,sum(bool(r[n]) for r in result),sum(r['orbit'] for r in result if r[n]),sum(r['orbit']*r[n] for r in result))
print([r for r in result if r['range']])

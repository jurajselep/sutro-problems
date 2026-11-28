"""Prove the integer frontier classification using exact Farkas certificates and splits."""
from itertools import product
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
from model import base,groups,families,family_vars
import lp

def prove(rows, bounds):
    matrix = np.array(list(rows.values()))
    r = linprog(np.zeros(lp.N), A_ub=-matrix[:,:lp.N],b_ub=matrix[:,lp.N],bounds=(None,None),method='highs')
    if r.status == 2:
        index = {k:i for i,k in enumerate(rows)}
        return ['farkas',[(index[k], v) for k,v in lp.subset_certificate(rows)]]
    assert r.success,r.message
    rounded=np.round(r.x).astype(int)
    fractional=np.abs(r.x-rounded)
    if fractional.max()>1e-5:
        j=next(i for i in [7,0,14,12,5,13,4,2,3,6,1,8,9,10,11] if fractional[i]>1e-5)
        value=int(np.floor(r.x[j]))
    else:
        point=tuple(int(rounded[i]) for i in family_vars)
        if point not in families:
            raise ValueError(dict(zip(lp.names,rounded.tolist())))
        for j, value in zip(family_vars,point):
            lo,hi=bounds[j]
            if lo!=value:
                value-=1
                break
            if hi!=value:
                break
        else:
            return ['family',families.index(point)]
    lo,hi=bounds[j]
    assert lo<=value<hi,(j,lo,value,hi)
    parts=[]
    for limit,cond in [((lo,value),value-lp.variables[j]),((value+1,hi),lp.variables[j]-value-1)]:
        bb=bounds[:];bb[j]=limit
        parts.append(prove({f'branch{len(rows)}':cond}|rows,bb))
    return ['split',j,value,*parts]

if __name__=='__main__':
    out={}
    for ix in product(*[range(len(o)) for o in groups]):
        rows=base.copy()
        for opts,i in zip(groups,ix): rows.update(opts[i])
        out[''.join(map(str,ix))] = prove(rows,[(-1000000,1000000)]*lp.N)
    Path('work/proofs.json').write_text(json.dumps(out))
    def count(t):return 1+(count(t[3])+count(t[4]) if t[0]=='split' else 0)
    print('subproblems',len(out),'nodes',sum(map(count,out.values())),'largest',max(map(count,out.values())))

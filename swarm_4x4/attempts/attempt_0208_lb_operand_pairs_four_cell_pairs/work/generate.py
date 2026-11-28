"""Find split/Farkas witnesses for integer infeasibility under the strict tier bounds."""
import lp
from lp import c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,d,dd,g
from itertools import product
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog

H=dd
base=lp.base.copy()
del base['hpair9']
for n in ('hinc','hfour','hnine','hcomb4','hcomb9','hhall4r','hhall9r'):
    del base[n]
base['hcap']=386-t0-n1-p-q1-n4-m4-q4-e4-r9
base.update(hI=H-120-c-g,
    hf4=4+m4+n1+d+2*p-H,hf9=r9+c+n1+d+2*p-22-H,
    hm4=n0+m4+36+2*d+4*p-2*H,hm9=n0+r9+c+10+2*d+4*p-2*H,
    hl4=c+2*(4+m4+n0+d)+4*p-36-2*H,hl9=c+2*(r9+c+n0+d)+4*p-76-2*H)
base.update(hcopyR4=c+t0+n0+2*m4+2*p-88-2*H,hcopyR9=3*c+t0+n0+2*r9+2*p-140-2*H,
            hcheapR4=t0+m4+2*p-28-2*H,hcheapR9=t0+r9+c+2*p-54-2*H)
groups=[lp.qoptions,
        [{'hp0':p-40},{'hp1':H-121}],
        [{'hca':base['hcheapR4']-1},{'hcb':n0+m4+36+4*p-2*H}],
        [{'hcc':base['hcheapR9']-1},{'hcd':n0+r9+c+10+4*p-2*H}],
        [{'outside':4*p-152-3*c-g},{'surplus':4*H-485-5*c}]]
def lookup(names):return dict((k,i) for i,k in enumerate(names))
def go(rows,nodes):
    nodes[0]+=1
    M=np.array(list(rows.values()))
    r=linprog(np.zeros(lp.N),A_ub=-M[:,:lp.N],b_ub=M[:,lp.N],bounds=(None,None),method='highs')
    if r.status==2:
        terms=lp.subset_certificate(rows)
        idx=lookup(rows)
        return [0,[[idx[k],v] for k,v in terms]]
    assert r.success,r.message
    fracs=np.abs(r.x-np.round(r.x))
    if max(fracs)<1e-5: raise ValueError(dict(zip(lp.names,r.x.round().astype(int).tolist())))
    j=next(i for i in [7,0,12,5,13,4,2,3,6,1,8,9,10,11] if fracs[i]>1e-5)
    v=int(np.floor(r.x[j]))
    return [1,j,v,go({'br'+str(nodes[0]):v-lp.variables[j]}|rows,nodes),
            go({'br'+str(nodes[0]):lp.variables[j]-v-1}|rows,nodes)]
result={}
for ix in product(*[range(len(opts)) for opts in groups]):
    b=base.copy()
    for opts,i in zip(groups,ix): b.update(opts[i])
    n=[0];t=go(b,n)
    result[''.join(map(str,ix))]=t
    print(ix,n[0],flush=True)
Path('work/return_proofs.json').write_text(json.dumps(result))

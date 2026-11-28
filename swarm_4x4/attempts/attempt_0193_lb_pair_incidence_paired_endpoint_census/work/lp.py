"""Each validated record is an exact nonnegative integer Farkas certificate A*x<=b, x>=0."""
from census import *
from math import lcm
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
@cache
def columns(k,u,spare):
    fs=[f for f in F if u>>f&1]
    ceiling=(0,8,12,14,15)[min(4,k)]
    opts=set()
    for ts,m,branch in stars(k):
        if ceiling-m.bit_count()<=spare:
            opts.add(tuple((m>>f)&1 for f in F)+tuple(-branch[f-1] for f in fs))
    return tuple(sorted(opts))

def matrices(v):
    p,d,c,h,u,spare,l,n2,more=v
    fs=[f for f in F if u>>f&1]
    kinds=[(1,l),(2,n2),*sorted(Counter(more).items())]
    blocks=[]; rhs=[]; names=[]
    for k,n in kinds:
        if k==1:
            opts=tuple(sorted(set(tuple((VS[t]>>f)&1 for f in F)+tuple((fm>>f)&1 for f in fs)
                        for t in T if 8-VS[t].bit_count()<=spare for fm in allowed(t,h,u))))
        else:opts=columns(k,u,spare)
        blocks.append(np.array(opts,dtype=np.int64).reshape((-1,15+len(fs))).T)
    widths=[a.shape[1] for a in blocks];w=sum(widths);mat=[]
    beg=0
    for (k,n),width in zip(kinds,widths):
        row=np.zeros(w,dtype=np.int64);row[beg:beg+width]=1;beg+=width
        mat.extend((row,-row));rhs.extend((n,-n));names.extend((f'd{k}<=',f'd{k}>='))
    acts=np.hstack(blocks)
    for f,row in zip(F,acts[:15]):
        level=32+2*((h>>f)&1)+((u>>f)&1)
        mat.append(-row);rhs.append(-level);names.append(f'f{f}>=')
        if not h>>f&1:
            mat.append(row);rhs.append(level);names.append(f'f{f}<=')
    for f,row in zip(fs,acts[15:]):
        mat.append(row);rhs.append(2);names.append(f'b{f}')
    return np.array(mat),np.array(rhs),names

def certify(v):
    a,b,nm=matrices(v);m=len(b)
    # An exact normalized Farkas ray is verified independently below using integers.
    sol=linprog(b,A_ub=-a.T,b_ub=np.zeros(a.shape[1]),A_eq=np.ones((1,m)),b_eq=[1],
                bounds=(0,None),options={'presolve':True},method='highs-ds')
    if sol.fun is None or sol.fun>=-1e-7:return None
    q=[Fraction(float(max(0,x))).limit_denominator(200000) for x in sol.x]
    den=lcm(*(r.denominator for r in q)); y=[int(r*den) for r in q]
    if max(y)>2**48:y=np.array(y,dtype=object)
    else:y=np.array(y,dtype=np.int64)
    if min(y)<0 or min(y@a,default=0)<0 or y@b>=0:return dict(status='uncertified')
    return dict(status='excluded',terms={n:int(i) for n,i in zip(nm,y) if i},
                contradiction=int(y@b))

if __name__=='__main__':
    data=json.loads((W/'cases.json').read_text())
    data.sort(key=lambda v:(v[3].bit_count() not in (2,3,4),v[0]!=38,v[0],v[3],v[4]))
    for v in data:
        cert=certify(v)
        print(json.dumps(dict(case=v,certificate=cert)),flush=True)

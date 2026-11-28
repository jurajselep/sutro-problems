"""Integer-checked separators for missed leaves of degree one in the selected graph."""
from basis import F,V,Q,work,parent,options
from collections import Counter,defaultdict
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
import numpy as np
import json

def vectors(case):
    P,D,C,h,n,sp,L,J,more=case
    near=[f for f in F if n&(1<<f)]
    opts=set()
    leaves,pairs=options(h,n)
    for a in leaves:
        t=a[0];fail=V[t]^Q[a]
        opts.add((1,0,*[2*int(x==t) for x in F],*[(fail>>f)&1 for f in near]))
    for (t,_),(u,_),fail in pairs:
        opts.add((0,1,*[int(x in (t,u,t^u)) for x in F],*[(fail>>f)&1 for f in near]))
    return near,sorted(opts)

def certificate(W,case,near,cols):
    # Drop all endpoint constraints. Every true branch contributes at
    # most degree minus two to the excess at any fixed near selector.
    rhs=[case[6],case[7],*W,*[2+sum(k-2 for k in case[8])]*len(near)]
    bounds=[(-1,1)]*17+[(0,1)]*len(near)
    ret=linprog(rhs,A_ub=-np.array(cols),b_ub=np.zeros(len(cols)),bounds=bounds,method='highs')
    assert ret.success
    if ret.fun>=-1e-7:return
    vals=[Fraction(float(x)).limit_denominator(1000000) for x in ret.x]
    den=lcm(*(x.denominator for x in vals));a=[int(x*den) for x in vals]
    assert all(x>=0 for x in a[17:]) and sum(i*j for i,j in zip(a,rhs))<0
    assert all(sum(i*j for i,j in zip(a,col))>=0 for col in cols)
    return a

def main():
    kept=[];seps=[];hist=Counter();k0=0
    for case,spectra in map(json.loads,(parent/'branch-survive.jsonl').read_text().splitlines()):
        near,cols=vectors(case)
        live=[]
        for res,W in spectra:
            k0+=1
            sep=certificate(W,case,near,cols)
            if sep is None:live.append([res,W])
            else:seps.append([case,res,W,sep])
        if live:kept.append([case,live])
        hist[case[0],bool(live)]+=1
    for name,rows in [('near-survive',kept),('near-certs',seps)]:
        (work/(name+'.jsonl')).write_text(''.join(json.dumps(r)+'\n' for r in rows))
    print('configurations',sorted(hist.items()),'spectra',k0,'certificates',len(seps))
if __name__=='__main__':main()

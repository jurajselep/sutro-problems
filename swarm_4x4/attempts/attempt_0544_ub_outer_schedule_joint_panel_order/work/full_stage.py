"""Producer-side four-product fans, split by first product and its fold gap."""
from seam import *
from cut_path import solve
from itertools import product
import argparse

def cases(stages,band):
    for s in stages:
        prods=sorted(users[s])
        assert len(prods)==4 and all(ops[i].code=='mul' for i in prods)
        folds={i:next(iter(users[i])) for i in prods}
        region={s,*prods,*folds.values()}
        for p in prods:
            region.update(i for i in deps[p] if ops[i].code=='copy' and abs(i-p)<=band)
        for a,b in targets:
            if a not in region or b<=max(region)+band+2:
                continue
            fixed={i:(max(0,i-band),i+band) for i in region}
            fixed[a]=(a+1,a+band)
            for p in prods:
                f=folds[p]
                if f<=p or abs(p-s)>band+3:
                    continue
                for earliest,later in ((f-band,f),(f+1,f+band)):
                    limits={**fixed}
                    lo=max(fixed[f][0],earliest)
                    hi=min(fixed[f][1],later)
                    if lo<=hi:
                        limits[f]=(lo,hi)
                        yield s,a,b,p,region,limits,[(p,q) for q in prods if q!=p]

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('cap',type=int)
    parser.add_argument('band',type=int)
    parser.add_argument('stages',type=int,nargs='+')
    parser.add_argument('--seconds',type=float,default=1)
    args=parser.parse_args()
    for j,(s,a,b,p,r,limits,branch) in enumerate(cases(args.stages,args.band)):
        solve(f'full-stage-{args.cap}-{args.band}-{s}-{a}-{p}-{j}',sorted(r),(a,b),
              limits,args.cap,args.seconds,branch,2)

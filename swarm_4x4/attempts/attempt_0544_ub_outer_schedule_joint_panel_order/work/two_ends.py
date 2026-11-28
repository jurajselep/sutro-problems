import argparse
from seam import *
from cut_path import solve

def sandwiches(style):
    for a,b in sorted(targets,key=lambda ab: ab[0]-ab[1]):
        q, = deps[b]-{a}
        if ops[q].code!='mul':
            continue
        for p in sorted(deps[a],reverse=True):
            if a-p>7 or ops[p].code!='mul':
                continue
            ingress = [p,a]
            middle = (a+b)//2
            emin = max(middle,b-13)
            ends = [[q,b]]
            ends.extend([s,q,b] for s in sorted(deps[q]) if ops[s].code=='copy')
            for e in ends:
                region = sorted(ingress+e)
                if style=='late':
                    positions={p:(p,min(a+4,middle-1)),a:(a+1,a+8),
                               q:(emin,b-1),b:(emin,b+5)}
                else:
                    positions={p:(p-3,min(a+6,middle-1)),a:(a-4,a+8),
                               q:(emin,b-2),b:(emin,b-1)}
                if len(e)==3:
                    s=e[0]
                    positions[s]=(max(0,s-5),s+3)
                yield a,b,p,q,region,positions

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('cap',type=int)
    parser.add_argument('style',choices=['late','early'])
    parser.add_argument('--seconds',type=float,default=2)
    args=parser.parse_args()
    for a,b,p,q,r,limits in sandwiches(args.style):
        solve(f'ends-{args.cap}-{args.style}-{a}-{b}-{p}-{r[2]}',
              r,(a,b),limits,args.cap,args.seconds,passes=1)

from lateral import *
from cut_path import solve
import argparse

def grow(region, hi, lo, n):
    frontier=[frozenset(region)]
    seen=set(frontier)
    while frontier:
        r=frontier.pop()
        yield sorted(r)
        if len(r)>=n:
            continue
        neighbors=set().union(*(deps[i]|users[i] for i in r))-r
        for j in sorted(neighbors):
            if lo<=j<hi:
                new=r|{j}
                if new not in seen:
                    seen.add(new)
                    frontier.append(new)

def cases(n,width,mode):
    seen=set()
    for a,b in targets:
        edge=a if mode=='advance' else b
        for p in packets():
            if a>=p[0] or p[-1]>=b or max(abs(i-edge) for i in p)>width:
                continue
            extent=(min(b,edge+width+1),max(a+1,edge-width))
            for r in grow(p,*extent,n):
                key=a,b,tuple(r)
                if key in seen:
                    continue
                seen.add(key)
                start=max(0,edge-width) if mode=='advance' else edge+1
                stop=edge if mode=='advance' else min(edge+width,len(ops)-1)
                if stop-start+1>=len(r):
                    yield r,(a,b),{i:(start,stop) for i in r}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('cap', type=int)
    p.add_argument('mode',choices=['advance','delay'])
    p.add_argument('size',type=int)
    p.add_argument('width',type=int)
    p.add_argument('--seconds',type=float,default=1)
    p.add_argument('--count',type=int,default=150)
    args=p.parse_args()
    pool=list(cases(args.size,args.width,args.mode))
    random.Random(544).shuffle(pool)
    for j,(r,ab,limits) in enumerate(pool[:args.count]):
        solve(f'lateral-path-{args.mode}-{args.cap}-{args.size}-{args.width}-{j}',
              r,ab,limits,args.cap,args.seconds,passes=1)

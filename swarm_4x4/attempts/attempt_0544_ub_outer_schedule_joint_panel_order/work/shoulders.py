"""Move both ends of a connected neighboring region through the target's lifetime."""
from lateral import *
from cut_path import solve
import argparse

def cases(width):
    packets_list=list(packets())
    seen=set()
    for a,b in targets:
        for start in packets_list:
            if not (a<start[0] and start[-1]<=a+width):
                continue
            f=start[-1]
            if ops[f].code!='add':
                continue
            chain=[f]
            while len(users[f])==1:
                f, = users[f]
                if f>=b:
                    break
                chain.append(f)
                if b-f>width:
                    continue
                for finish in [[f]] + [[q,f] for q in sorted(deps[f]) if q not in chain and b-width<=q<b]:
                    front=set(start)-set(finish)
                    if len(front)<2:
                        continue
                    r=sorted(set(start)|set(chain)|set(finish))
                    limits={i:(max(0,a-width),a) for i in front}
                    limits.update({i:(b+1,min(len(ops)-1,b+width)) for i in finish})
                    for i in r:
                        limits.setdefault(i,(max(0,i-width),min(len(ops)-1,i+width)))
                    key=(a,b,tuple(sorted(limits.items())))
                    if key in seen:
                        continue
                    seen.add(key)
                    yield r,(a,b),limits

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('cap',type=int)
    p.add_argument('width',type=int)
    p.add_argument('--seconds',type=float,default=1.5)
    args=p.parse_args()
    for j,(r,ab,limits) in enumerate(cases(args.width)):
        solve(f'shoulders-{args.cap}-{args.width}-{j}',r,ab,limits,args.cap,args.seconds,passes=2)

import argparse
from seam import *
from cut_path import solve

def forks(width):
    for a,b in targets:
        for p in sorted(deps[a]):
            if ops[p].code != 'mul' or a-p>20:
                continue
            for s in sorted(deps[p]):
                if ops[s].code != 'copy' or a-s>20:
                    continue
                for q in sorted(users[s]-{p}):
                    if ops[q].code!='mul' or abs(q-a)>width:
                        continue
                    f, = users[q]
                    if abs(f-a)>width or f==a:
                        continue
                    region = [a,p,s,q,f]
                    if len(set(region))<5:
                        continue
                    yield a,b,p,q,s,sorted(region)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('cap',type=int)
    parser.add_argument('width',type=int)
    parser.add_argument('--seconds',type=float,default=1.5)
    args=parser.parse_args()
    for a,b,p,q,s,r in forks(args.width):
        # Keep the closing consumer in the stable suffix, and partition
        # by which multiplication consumes the shared staging copy first.
        if max(r)>=b-3:
            continue
        for branch in [(p,q),(q,p)]:
            positions={a:(a+1,min(a+args.width,b-3))}
            solve(f'delay-{args.cap}-{args.width}-{a}-{p}-{q}-{s}-{branch[0]}',
                  r,(a,b),positions,args.cap,args.seconds,branch,1)

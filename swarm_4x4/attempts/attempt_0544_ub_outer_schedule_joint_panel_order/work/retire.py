"""Advance sibling consumers on an operand shared by the target's producer."""
from lateral_path import *
from cut_path import solve

def group(stage,p):
    group={p}
    for i in sorted(deps[p]-{stage}):
        if ops[i].code=='copy' and p-i<=6:
            group.add(i)
    for i in sorted(users[p]):
        if ops[i].code=='add':
            group.add(i)
    return group

def cases(width):
    for a,b in targets:
        for producer in sorted(deps[a]):
            if ops[producer].code!='mul':
                continue
            for stage in sorted(deps[producer]):
                if ops[stage].code!='copy' or a-stage>width:
                    continue
                siblings=[i for i in sorted(users[stage]) if ops[i].code=='mul' and abs(a-i)<=width and i!=producer]
                for n in range(1,len(siblings)+1):
                    for combination in combinations(siblings,n):
                        movable=set.union(*(group(stage,i) for i in combination))
                        if a in movable or max(movable)>min(b-3,a+2*width):
                            continue
                        crossing=tuple(i for i in combination if i>a)
                        if not crossing:
                            continue
                        r=sorted(movable|{stage})
                        lo=max(0,stage-width//2)
                        hi=min(a+width,b-3)
                        limits={i:(lo,hi) for i in r}
                        limits[a]=(a+1,min(hi,a+len(r)))
                        for i in crossing:
                            limits[i]=(lo,a)
                        for i in crossing:
                            yield a,b,producer,i,r,limits

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('cap',type=int)
    p.add_argument('width',type=int)
    p.add_argument('--seconds',type=float,default=1.5)
    args=p.parse_args()
    for j,(a,b,p,i,r,limits) in enumerate(cases(args.width)):
        for branch in [(p,i),(i,p)]:
            solve(f'retire-{args.cap}-{j}-{a}-{i}-{branch[0]}',r,(a,b),
                  limits,args.cap,args.seconds,branch,2)

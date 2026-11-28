"""Force both branches of a shared staging producer to finish early."""
import argparse
from itertools import combinations

from seam import ops, deps, targets
from cumulative import search, output_suffix
from cut_path import solve

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--cap',type=int,default=665)
    p.add_argument('--seconds',type=float,default=3)
    p.add_argument('--advances',nargs='+',type=int,default=[1,3])
    p.add_argument('--path',action='store_true')
    p.add_argument('--only',nargs='*',type=int)
    args = p.parse_args()
    fresh = []
    for a,b in targets:
        q, = deps[b]-{a}
        if ops[q].code=='mul':
            fresh.append((a,b,q,{i for i in deps[q] if ops[i].code=='copy'}))
    for (a,b,q,s1),(c,d,r,s2) in combinations(fresh,2):
        if args.only and (b not in args.only or d not in args.only):
            continue
        joint = s1 & s2
        if not joint:
            continue
        for stages in (joint,s1|s2):
            for advance in args.advances:
                region = stages | output_suffix(q) | output_suffix(r)
                lower = max(0,min(region)-4)
                if min(b,d)-advance < lower:
                    continue
                limits = {b:(lower,b-advance),d:(lower,d-advance)}
                name = f'dual{args.cap}-{b}-{d}-{len(stages)}-{advance}'
                if args.path:
                    solve("path-"+name,sorted(region),(a,b),limits,args.cap,args.seconds,passes=2)
                else:
                    search(name,a,b,region,limits,args.seconds,args.cap)

if __name__=='__main__':
    main()

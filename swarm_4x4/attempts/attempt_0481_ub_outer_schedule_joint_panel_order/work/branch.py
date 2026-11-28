"""Branch on the first product from a shared stage and its closing add."""
import argparse
from seam import deps, ops, targets
from cut_path import solve
from fan import output_suffix

def main():
    p = argparse.ArgumentParser()
    p.add_argument('suite',choices=('straddle','row','column'))
    p.add_argument('--seconds',type=float,default=5)
    args = p.parse_args()
    if args.suite=='straddle':
        region = [56,63,67,68,126]
        for offset in range(60,68,2):
            limits = {56:(56,56),63:(58,58),68:(offset,offset+1)}
            solve(f'straddle-664-split-{offset}',region,(42,68),limits,664,args.seconds,passes=2)
        return
    pairs = [(126,107),(126,136),(107,136)] if args.suite=='row' else [(130,134),(130,136),(134,136)]
    start = {b:a for a,b in targets}
    for b,d in pairs:
        a,c = start[b],start[d]
        q, = deps[b]-{a}
        r, = deps[d]-{c}
        assert ops[q].code==ops[r].code=='mul'
        shared = deps[q] & deps[r]
        for stages in (shared,deps[q]|deps[r]):
            region = stages | output_suffix(q) | output_suffix(r)
            limits = {b:(max(0,min(region)-4),b-1),d:(max(0,min(region)-4),d-1)}
            for branch in ((q,r),(r,q)):
                name = f'branch-{b}-{d}-{len(stages)}-{branch[0]}'
                solve(name,sorted(region),(a,b),limits,664,args.seconds,branch,passes=2)

if __name__=='__main__':
    main()

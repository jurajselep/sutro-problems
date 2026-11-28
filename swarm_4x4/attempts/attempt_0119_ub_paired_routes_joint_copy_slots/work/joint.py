"""Test competitor creation on merged schedules that individually score 666–667."""
from collections import Counter
from itertools import cycle
import argparse
import hashlib
import random
import time

from coalesce import HERE, ea, graph, check
from compact import order_proposals
from exchange import CutPrices, SCALE, insert


def candidates(name, rng):
    p,_ = ea.parse_ir_to_ssa((HERE/f'{name}.ir').read_text())
    options = list(order_proposals(p, 3))
    rng.shuffle(options)
    return p,iter(options)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('names',nargs='+')
    ap.add_argument('--seconds',type=float,default=145)
    opt=ap.parse_args()
    deadline=time.monotonic()+opt.seconds
    rng=random.Random(119)
    pools=cycle((name,*candidates(name,rng)) for name in opt.names)
    seen=set()
    routed_seen=set()
    counts=Counter()
    fastest=0
    for name,base,opts in pools:
        if time.monotonic()>=deadline:
            break
        item=next(opts,None)
        if item is None:
            break
        move,p=item
        key=tuple(p.ops),p.outputs
        if key in seen:
            counts['duplicate merged']+=1
            continue
        seen.add(key)
        physical,score,exact=ea.solve_tier_exact(p,cutoff=668,max_tier=8,time_limit=.6)
        counts['merged result',score, bool(physical)]+=1
        if not physical or score<666:
            continue
        roots=graph(base)[0]
        root=roots[move[0]]
        cp=CutPrices(p, physical)
        # Use the deleted-copy window and the shifted merged capture.
        lo=min(move[0]-32,move[2])-4
        hi=max(move[1]-32,move[2])+9
        total, menu=cp.additions(p,(lo,hi))
        counts['generated competitor placements']+=total
        r=graph(p)[0]
        screened=[(bound,v,gap,subset) for bound,v,gap,subset in menu
                  if bound <= 664*SCALE and r[v] != root]
        counts['surviving placements']+=len(screened)
        for bound,v,gap,subset in screened:
            if time.monotonic()>=deadline:
                break
            q=insert(p,v,gap,subset)
            assert q is not None
            qkey=tuple(q.ops),q.outputs
            if qkey in routed_seen:
                continue
            routed_seen.add(qkey)
            price,ir,exact=check(q,665)
            counts['competitor result',price,bool(ir)]+=1
            if ir:
                (HERE/'joint_gain.ir').write_text(ir)
                print('witness',name,move,score,v,gap,subset,bound/SCALE,price,flush=True)
                break
        else:
            if len(seen)//100>fastest:
                fastest = len(seen)//100
                print('status',len(seen),dict(counts),flush=True)
            continue
        if (HERE/'joint_gain.ir').exists():
            break
    print('final',len(seen),dict(counts),flush=True)


if __name__=='__main__':
    main()

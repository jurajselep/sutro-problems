"""Price address 2–9 handoffs from the longer overlapping replica."""
import argparse
from collections import Counter
from math import isqrt
import random
import time
from pathlib import Path

from exchange import candidate, allocate, make_case, ea, WORK


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('paths',nargs='+',type=Path)
    parser.add_argument('--seconds',type=int,default=100)
    args=parser.parse_args()
    deadline=time.monotonic()+args.seconds
    stats=Counter()
    menu=[]
    seen=set()
    best=(667,0)
    for path in args.paths:
        for case in make_case(path,any_cheap=True):
            a,b,root,readers,nodes,_,span,outputs,oldloc=case
            tier=isqrt(oldloc[b]-1)+1
            if tier not in (2,3):
                continue
            order=tuple(nodes)
            # The first three surviving cuts after the long replica's birth.
            # Later cuts tend to test unrelated co-residency.
            cuts=[v for v in order if b < v <= max(readers)][:3]
            case=a,b,root,readers,nodes,cuts,span,outputs,oldloc
            pivots={order.index(v) for v in readers|set(cuts)}
            for pivot in range(1,len(order)):
                if min(abs(pivot-i) for i in pivots)>2:
                    continue
                for L in range(1,min(4,pivot)+1):
                    for R in range(1,min(4,len(order)-pivot)+1):
                        edited=order[:pivot-L]+order[pivot:pivot+R]+order[pivot-L:pivot]+order[pivot+R:]
                        menu.append((path,case,tier,edited))
    random.Random(355).shuffle(menu)
    for path,case,tier,order in menu:
        if time.monotonic()>deadline:
            break
        stats['orders']+=1
        for p,eligible,raw,shrink,cuts in candidate(case,order,target_tier=tier):
            key=tuple(p.ops),eligible,tier
            if key in seen:
                continue
            seen.add(key)
            loc,score,exact=allocate(p,cutoff=best[0]+1,eligible=eligible,eligible_tier=tier,time_limit=.35)
            stats[score if loc else 'cutoff or timeout']+=1
            if not loc or (score,-shrink)>=best:
                continue
            original=case[8][case[1]]
            hit=next(i for i in eligible if isqrt(loc[i]-1)+1==tier)
            prior=loc[hit]
            loc={i: original if v==prior else prior if v==original else v for i,v in loc.items()}
            ir=ea.emit_ir_from_ssa(p,loc)
            assert ea.verify_and_score_ir(ir)==score
            best=score,-shrink
            detail=dict(seed=str(path),replicas=case[:3],readers=sorted(case[3]),span=case[6],
                        shrink=shrink,cuts=cuts,hits=[(raw[hit-32].dest,raw[hit-32].code)],
                        exact=exact,score=score,order=order,slot=original)
            print({k:v for k,v in detail.items() if k!='order'},flush=True)
            (WORK/'mid_tier.ir').write_text(ir)
            (WORK/'mid_tier.txt').write_text(repr(detail)+'\n')
    print('finish',dict(stats),flush=True)


if __name__=='__main__':
    main()

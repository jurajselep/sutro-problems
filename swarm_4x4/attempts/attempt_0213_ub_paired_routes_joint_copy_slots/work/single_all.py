"""Screen all inputs for a separated chain with three operand-serving locations."""
import argparse
from collections import Counter
from pathlib import Path
import random

from probe import ea, rebuild, input_routes
from paired_price import Screen, SCALE, priced_routes
import numpy as np

HERE = Path(__file__).resolve().parent

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('--limit',type=int,default=700)
    args=ap.parse_args()
    p,_=ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    screen = Screen(p,8)
    count=0
    choices=[]
    for root in range(32):
        for part,gaps,cost in priced_routes(screen,root,2,'all-served',200):
            count+=len(gaps)
            floor=(cost+screen.offsets).max(axis=1)
            for idx in np.flatnonzero(floor<=args.cap*SCALE):
                choices.append((int(floor[idx]),root,tuple(map(int,gaps[idx])),part))
    rng=random.Random(213)
    rng.shuffle(choices)
    choices.sort(key=lambda row:row[0])
    print('menu',count,'survivors',len(choices),flush=True)
    best=args.cap
    rank=()
    count=Counter()
    seen=set()
    for lower,r,gaps,part in choices:
        if len(seen)>=args.limit or lower>best*SCALE:
            break
        pr=rebuild(p,{r:(gaps,part)})
        key=tuple(pr.ops)
        if key in seen:continue
        seen.add(key)
        addr,cost,exact=ea.solve_tier_exact(pr,cutoff=best+1,max_tier=8,time_limit=1.25)
        if addr is None:
            count['unresolved' if cost>=10**9 else 'cutoff']+=1
            continue
        assert cost*SCALE>=lower
        count[cost,exact]+=1
        _,cc,_=input_routes(pr)
        physical=[addr[r]]+[addr[pr.ops[i].dest] for i in cc[r]]
        tiers=list(map(ea.addr_cost,physical))
        quality=(len(set(tiers)),tiers==sorted(tiers,reverse=True),cc[r][1]-cc[r][0])
        if not rank or cost<best or cost==best and quality>rank:
            best,rank=cost,quality
            print('witness',r,gaps,part,physical,'lower',lower/SCALE,cost,exact,flush=True)
            ir=ea.emit_ir_from_ssa(pr,addr)
            assert ea.verify_and_score_ir(ir)==cost
            (HERE/f'single_all_{args.cap}.ir').write_text(ir)
    print('summary',len(seen),best if rank else 'no-witness',dict(count),flush=True)

if __name__=='__main__':
    main()

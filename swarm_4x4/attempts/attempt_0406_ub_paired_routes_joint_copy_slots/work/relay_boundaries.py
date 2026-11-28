"""Jointly retime both precursor captures feeding the separated B[3,1] route."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random

import numpy as np

from joint_shared_read import ea, input_routes, rebuild, WORK, Screen, SCALE, menus


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('ir',type=Path)
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--radius',type=int,default=14)
    ap.add_argument('--limit',type=int,default=1400)
    args=ap.parse_args()
    rng=random.Random(406)
    p,_=ea.parse_ir_to_ssa(args.ir.read_text())
    screen=Screen(p,8)
    a,b=30,31
    opts=list(product(range(2),repeat=4))
    la,fa=menus(screen,a,opts,args.radius)
    lb,fb=menus(screen,b,opts,args.radius)
    floor=(fa[:,None,:]+fb[None,:,:]+np.asarray(screen.offsets)).max(axis=-1)
    menu=[(int(floor[i,j]),la[i],lb[j]) for i,j in zip(*np.nonzero(floor<=args.cap*SCALE))]
    rng.shuffle(menu)
    menu.sort(key=lambda x:(x[0], -len(set(x[1][1]))-len(set(x[2][1]))))
    print('projected',floor.size,'survived',len(menu),flush=True)
    seen=set()
    stats=Counter()
    quality=()
    best=args.cap
    for bound,x,y in menu:
        if bound>best*SCALE or len(seen)>=args.limit:
            break
        for routes in ({a:x,b:y},{b:y,a:x}):
            p2=rebuild(p,routes)
            if p2 is None or tuple(p2.ops) in seen:
                continue
            seen.add(tuple(p2.ops))
            addr,score,exact=ea.solve_tier_exact(p2,max_tier=8,cutoff=best+1,time_limit=.8)
            if addr is None:
                stats['cutoff' if score<10**9 else 'unresolved']+=1
                continue
            assert score*SCALE>=bound
            stats[score,exact]+=1
            _,cs,us=input_routes(p2)
            both=all(cs[r]!=screen.copies[r] for r in (a,b))
            rank=(both,len(set(x[1]))+len(set(y[1])))
            if exact and (score<best or (score==best and rank>quality)):
                ir=ea.emit_ir_from_ssa(p2,addr)
                assert ea.verify_and_score_ir(ir)==score
                (WORK/f'{args.label}.ir').write_text(ir)
                (WORK/f'{args.label}.recipe').write_text(repr((str(args.ir),routes,score))+'\n')
                print('witness',score,routes,cs[a],cs[b],rank,flush=True)
                best,quality=score,rank
    print('summary',len(seen),dict(stats),flush=True)

if __name__=='__main__':
    main()

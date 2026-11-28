"""Keep a separated two-hop route while rerouting a competing input capture."""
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
    ap.add_argument('paths',nargs='+',type=Path)
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('--root',type=int,default=29)
    ap.add_argument('--radius',type=int,default=7)
    ap.add_argument('--limit',type=int,default=1650)
    args=ap.parse_args()
    rng=random.Random(406)
    best,rank=args.cap,()
    for path in args.paths:
        p,h=ea.parse_ir_to_ssa(path.read_text())
        screen=Screen(p,8)
        offsets=np.asarray(screen.offsets)
        a,b=screen.copies[args.root]
        stats=Counter()
        choices=[]
        for root,us in enumerate(screen.uses):
            if root==args.root or len(us)!=4:
                continue
            options=list(product(range(2),repeat=4))
            edits,deltas=menus(screen,root,options,args.radius)
            bounds=(deltas+offsets).max(axis=1)
            stats['priced']+=len(edits)
            choices.extend((int(bounds[j]),root,edits[j]) for j in np.flatnonzero(bounds<=best*SCALE))
        stats['survived']=len(choices)
        rng.shuffle(choices)
        choices.sort(key=lambda x:(x[0], min((abs(x[2][0][0]-b),abs(x[2][0][0]-a))) if x[2][0] else 1))
        q0=tuple(p.ops)
        seen={q0}
        for bound,r,edit in choices:
            if bound>best*SCALE or stats['allocated']>=args.limit:
                break
            q=rebuild(p,{r:edit})
            if q is None or tuple(q.ops) in seen:
                continue
            seen.add(tuple(q.ops))
            stats['allocated']+=1
            addr,cost,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=best+1,time_limit=.75)
            if addr is None:
                stats['cutoff' if cost<10**9 else 'unresolved']+=1
                continue
            assert cost*SCALE>=bound
            stats[cost,exact]+=1
            _,cs,us=input_routes(q)
            nodes=[args.root]+[q.ops[i].dest for i in cs[args.root]]
            # Prefer changing which copy serves peer products to moving its copy.
            original_peer_values=[p.ops[i].srcs[j] for i,j in screen.uses[r]]
            previous_partition=tuple(0 if v==r else 1 for v in original_peer_values)
            quality=(previous_partition!=edit[1], -abs((edit[0] or (b,))[0]-b),
                       len(set(ea.addr_cost(addr[v]) for v in nodes)))
            if exact and (cost<best or (cost==best and quality>rank)):
                ir=ea.emit_ir_from_ssa(q,addr)
                assert ea.verify_and_score_ir(ir)==cost
                (WORK/f'{args.label}.ir').write_text(ir)
                (WORK/f'{args.label}.recipe').write_text(repr((str(path),args.root,r,edit,cost))+'\n')
                print('witness',cost,path,args.root,r,edit,previous_partition,[addr[v] for v in nodes],flush=True)
                best,rank=cost,quality
        print('summary',path,dict(stats),flush=True)

if __name__=='__main__':
    main()

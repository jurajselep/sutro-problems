"""Rational screening of neighboring route edits around the separated tie."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import random

import numpy as np

from search import HERE, describe, ea
from probe import rebuild
from paired_price import Screen,SCALE,priced_routes,collect
from plateau import convert


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--pair',action='store_true')
    ap.add_argument('--path',type=Path,default=HERE/'first_tie.ir')
    ap.add_argument('--root',type=int,default=29)
    ap.add_argument('--limit',type=int,default=4000)
    ap.add_argument('--label',default='squeeze')
    args=ap.parse_args()
    p,_=ea.parse_ir_to_ssa(args.path.read_text())
    screen=Screen(p,8)
    offsets=np.array(screen.offsets)
    rng=random.Random(340)
    menus={}
    todo=[]
    for r in range(32):
        if r==args.root:
            continue
        options=[]
        price=[]
        for n in range(3 if r in range(28,32) or r in (3,7,11,15) else 2):
            rows,deltas=collect(priced_routes(screen,r,n,'transport',80))
            keep=(deltas+offsets<=(args.cap+(2 if args.pair else 0))*SCALE).all(axis=1)
            for i in np.flatnonzero(keep):
                edit=convert(rows[i])
                options.append(edit)
                price.append(deltas[i])
        if options:
            menus[r]=(options,np.array(price))
        if not args.pair:
            todo.extend((int(max(d+offsets)),{r:e}) for e,d in zip(options,price))
    if args.pair:
        # Compare each late operand to roots with a read in the same local window.
        late=set(range(28,32))|{3,7,11,15}
        for r,s in combinations(menus,2):
            if r not in late and s not in late:
                continue
            ur=[i for i,_ in screen.uses[r]]
            us=[i for i,_ in screen.uses[s]]
            if min(abs(x-y) for x in ur for y in us)>7:
                continue
            oq,cq=menus[r]
            op,cp=menus[s]
            keep=(cq+cp.min(axis=0)+offsets<=args.cap*SCALE).all(axis=1)
            for i in np.flatnonzero(keep):
                bound=(cq[i]+cp+offsets).max(axis=1)
                hits=np.flatnonzero(bound<=args.cap*SCALE)
                if len(hits)>90:
                    hits=np.array(rng.sample(hits.tolist(),90))
                for j in hits:
                    todo.append((int(bound[j]),{r:oq[i],s:op[j]}))
    counts=Counter()
    seen=set()
    print('menus',[(r,len(ops)) for r,(ops,_) in menus.items()],'survivors',len(todo),flush=True)
    rng.shuffle(todo)
    # Explore all plausible one-root edits. Spread the paired sample over bounds.
    if not args.pair:
        todo.sort(key=lambda item:item[0])
    for bound, edits in todo:
        for ordered in (edits,dict(reversed(edits.items()))) if len(edits)>1 and len({g for gs,_ in edits.values() for g in gs})<sum(len(gs) for gs,_ in edits.values()) else (edits,):
            q=rebuild(p,ordered)
            if q is None or tuple(q.ops) in seen:
                continue
            seen.add(tuple(q.ops))
            addr,score,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=args.cap+1,time_limit=1)
            assert score*SCALE>=bound
            if addr and exact:
                ir=ea.emit_ir_from_ssa(q,addr)
                assert ea.verify_and_score_ir(ir)==score
                (HERE/f'{args.label}.ir').write_text(ir)
                print('witness',score,edits,describe(q,addr,args.root),flush=True)
                return
            counts[score,exact,bool(addr)]+=1
        if len(seen)>=args.limit:
            break
    print('summary',len(seen),sorted(counts.items()),flush=True)


if __name__=='__main__':
    main()

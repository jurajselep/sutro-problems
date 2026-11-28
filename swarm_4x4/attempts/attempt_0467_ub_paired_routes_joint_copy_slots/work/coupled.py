"""Re-price two relay routes that compete for tier one in adjoining panels."""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import random
import time

import numpy as np
from overlap import fees
from packet import ea, input_routes, packets, rebuild
from pin import allocate
from wide import SCALE, Screen


def route_menu(screen,root,span):
    reads=[i for i,_ in screen.uses[root]]
    edits=[None]
    prices=[np.array(screen.offsets)[None,:]]
    for part in product(range(3),repeat=4):
        if 1 not in part or part.count(2)<2:
            continue
        first=min(i for i,k in zip(reads,part) if k)
        final=min(i for i,k in zip(reads,part) if k==2)
        gaps1=set(range(max(0,first-span),first+1))
        gaps2=set(range(max(0,final-span),final+1))
        gaps1.update(p for p in screen.copies[root] if p<=first)
        gaps2.update(p for p in screen.copies[root] if p<=final)
        pairs=[(a,b) for a,b in product(sorted(gaps1),sorted(gaps2)) if a<b]
        if pairs:
            edits.extend((gaps,part) for gaps in pairs)
            prices.append(fees(screen,root,part,np.asarray(pairs).T))
    return edits,np.vstack(prices)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('label')
    p.add_argument('--roots',nargs='+',type=int,default=[28,29,30,31])
    p.add_argument('--seconds',type=int,default=135)
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--span',type=int,default=4)
    p.add_argument('--radius',type=int,default=7)
    p.add_argument('--double',action='store_true')
    p.add_argument('--skip-fixed',action='store_true')
    p.add_argument('--per-order',type=int,default=0)
    args=p.parse_args()
    rng=random.Random(467)
    seed,_=ea.parse_ir_to_ssa(args.source.read_text())
    if args.double:
        variants=[((first,second),second_order,root)
                  for root,peer in combinations(args.roots,2)
                  for first,first_order in packets(seed,root,args.radius,False)
                  for second,second_order in packets(first_order,peer,args.radius,False)
                  if first[0]!=first[2] and second[0]!=second[2]]
    else:
        variants=[(move,trace,root) for root in args.roots
                  for move,trace in packets(seed,root,args.radius,True)]
    rng.shuffle(variants)
    if not args.skip_fixed:
        variants.insert(0,(None,seed,None))
    start=time.monotonic()
    counts=Counter()
    seen=set()
    order_keys=set()
    best=args.cap
    for move,program,required in variants:
        if time.monotonic()-start>=args.seconds:
            break
        key=(required,tuple(program.ops),program.outputs)
        if key in order_keys:
            continue
        order_keys.add(key)
        screen=Screen(program,8)
        counts['orders']+=1
        menus={r:route_menu(screen,r,args.span) for r in args.roots}
        order_trials=0
        for r,s in combinations(args.roots,2):
            if time.monotonic()-start>=args.seconds:
                break
            if required is not None and required not in (r,s):
                continue
            re,rf=menus[r]
            se,sf=menus[s]
            offsets=np.array(screen.offsets)
            floors=(rf[:,None,:]+sf[None,:,:]-offsets).max(axis=-1)
            counts['projected']+=floors.size-1
            candidates=list(zip(*np.nonzero(floors<=best*SCALE)))
            if args.per_order:
                rng.shuffle(candidates)
                candidates.sort(key=lambda pair: floors[pair])
            for i,j in candidates:
                if args.per_order and order_trials>=args.per_order:
                    break
                if (i==0 and j==0) or time.monotonic()-start>=args.seconds:
                    continue
                counts['projection_survivors']+=1
                edits={root:route for root,route in ((r,re[i]),(s,se[j])) if route is not None}
                for route in (edits,dict(reversed(list(edits.items())))):
                    trace=rebuild(program,route)
                    key=(tuple(trace.ops),trace.outputs)
                    if key in seen:
                        continue
                    seen.add(key)
                    order_trials+=1
                    addr,score,exact=allocate(trace,(),best)
                    if not addr:
                        counts['excluded' if exact else 'unresolved']+=1
                        continue
                    assert score*SCALE>=floors[i,j]
                    counts[score,exact]+=1
                    if exact:
                        best=score
                        ir=ea.emit_ir_from_ssa(trace,addr)
                        assert ea.verify_and_score_ir(ir)==score
                        path=Path(__file__).resolve().parent
                        (path/f'{args.label}.ir').write_text(ir)
                        recipe=(str(args.source),move,required,route,score)
                        (path/f'{args.label}.recipe').write_text(repr(recipe)+'\n')
                        print('witness',recipe,flush=True)
                        if score<args.cap or args.cap==664:
                            return
        if counts['orders']%25==0:
            print('progress',dict(counts),round(time.monotonic()-start,1),flush=True)
    print('summary',len(seen),dict(counts),round(time.monotonic()-start,1),flush=True)


if __name__=='__main__':
    main()

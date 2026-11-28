"""Release the two relay multiplications' A captures in one price screen."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import time

import numpy as np
from coupled import route_menu
from overlap import fees
from packet import ea, input_routes, packets, rebuild
from pin import allocate
from wide import SCALE, Screen


def partners(screen,root,part,stages):
    peers=[]
    for (i,j),stage in zip(screen.uses[root],part):
        if stage not in stages:
            continue
        peer=screen.roots.get(screen.program.ops[i].srcs[1-j])
        if peer is not None and peer not in peers and len(screen.copies[peer])<=2:
            peers.append(peer)
    return tuple(peers[:2])


def peer_menu(screen,root,width):
    reads=[i for i,_ in screen.uses[root]]
    edits=[None,((),(0,)*4)]
    prices=[np.asarray(screen.offsets)[None,:],fees(screen,root,(0,)*4,())]
    for part in product(range(2),repeat=4):
        if not any(part):
            continue
        first=min(i for i,k in zip(reads,part) if k)
        gaps=set(range(max(0,first-width),first+1))
        gaps.update(p for p in screen.copies[root] if p<=first)
        edits.extend(((g,),part) for g in sorted(gaps))
        prices.append(fees(screen,root,part,np.array([sorted(gaps)])))
    return edits,np.vstack(prices)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('source',type=Path)
    parser.add_argument('label')
    parser.add_argument('--cap',type=int,default=664)
    parser.add_argument('--roots',type=int,nargs='+',default=[28,29,30,31])
    parser.add_argument('--seconds',type=int,default=120)
    parser.add_argument('--radius',type=int,default=5)
    parser.add_argument('--width',type=int,default=3)
    parser.add_argument('--skip-fixed',action='store_true')
    parser.add_argument('--per-order',type=int,default=0)
    args=parser.parse_args()
    clock=time.monotonic
    start=clock()
    seed,_=ea.parse_ir_to_ssa(args.source.read_text())
    orders=[] if args.skip_fixed else [(None,root,seed) for root in args.roots]
    moves=[(m,root,trace) for root in args.roots for m,trace in packets(seed,root,args.radius,True)]
    random.Random(467).shuffle(moves)
    orders.extend(moves)
    counts=Counter()
    seen=set()
    order_keys=set()
    for move,root,program in orders:
        if clock()-start>args.seconds:
            break
        order_key=(root,tuple(program.ops))
        if order_key in order_keys:
            continue
        order_keys.add(order_key)
        screen=Screen(program,8)
        counts['orders']+=1
        edits,prices=route_menu(screen,root,args.width)
        menus={}
        offset=np.asarray(screen.offsets)
        order_trials=0
        for route,primary in zip(edits[1:],prices[1:]):
            if clock()-start>args.seconds or args.per_order and order_trials>=args.per_order:
                break
            part=route[1]
            # When only one product is routed through the relay, release its
            # partner together with the first final-copy product's partner.
            stages=(1,) if part.count(1)>=2 else (1,2)
            pair=partners(screen,root,part,stages)
            if len(pair)!=2:
                continue
            if pair not in menus:
                r,s=pair
                re,rp=peer_menu(screen,r,args.width)
                se,sp=peer_menu(screen,s,args.width)
                menus[pair]=(re,se,rp[:,None,:]+sp[None,:,:]-2*offset)
            re,se,delta=menus[pair]
            floors=(primary+delta).max(axis=-1)
            counts['projected']+=floors.size
            rows,cols=np.nonzero(floors<=args.cap*SCALE)
            counts['projection_survivors']+=len(rows)
            for i,j in zip(rows,cols):
                if clock()-start>args.seconds or args.per_order and order_trials>=args.per_order:
                    break
                changes={root:route}
                changes.update((peer,new) for peer,new in zip(pair,(re[i],se[j])) if new is not None)
                # Changes are ordered both ways when new copies share a cut.
                for order in (changes,dict(reversed(list(changes.items())))):
                    trace=rebuild(program,order)
                    key=(tuple(trace.ops),trace.outputs)
                    if key in seen:
                        continue
                    seen.add(key)
                    order_trials+=1
                    addr,score,exact=allocate(trace,(),args.cap)
                    if addr is None:
                        counts['excluded' if exact else 'unresolved']+=1
                        continue
                    assert score*SCALE>=floors[i,j]
                    ir=ea.emit_ir_from_ssa(trace,addr)
                    assert ea.verify_and_score_ir(ir)==score
                    output=Path(__file__).resolve().parent
                    (output/f'{args.label}.ir').write_text(ir)
                    recipe=(str(args.source),move,root,order,score)
                    (output/f'{args.label}.recipe').write_text(repr(recipe)+'\n')
                    counts[score,exact]+=1
                    print('witness',recipe,flush=True)
                    if args.cap==664 or score<args.cap:
                        return
        if counts['orders']%25==0:
            print('progress',dict(counts),round(clock()-start,1),flush=True)
    print('summary',len(seen),dict(counts),round(clock()-start,1),flush=True)


if __name__=='__main__':
    main()

"""Reroute a peer across the intermediate-tier occupancy of a descending chain."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys
import time

import numpy as np

from joint_shared_read import ea, input_routes, rebuild, WORK, Screen, SCALE, menus
sys.path.append(str(next(WORK.parents[1].glob('attempt_0340*/work'))))
from ordered_tiers import allocate


def trial_routes(screen, root, peers, radius, cap, stats, all_homes):
    offset = np.asarray(screen.offsets)
    parts = [(1,1,2,2),(1,2,1,2),(1,2,2,2),(0,1,2,2),(1,0,2,2),(1,2,0,2),(1,2,2,0)]
    if all_homes:
        parts=[p for p in parts if 0 in p]
    primary, first = menus(screen,root,parts,radius,True)
    for peer in peers:
        partitions=list(product(range(2),repeat=4))
        other, second=menus(screen,peer,partitions,radius)
        floors=(first[:,None,:]+second[None,:,:]+offset).max(axis=-1)
        stats['projected']+=floors.size
        for i,j in zip(*np.nonzero(floors<=cap*SCALE)):
            yield int(floors[i,j]),{root:primary[i], peer:other[j]}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('paths',type=Path,nargs='+')
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('--radius',type=int,default=7)
    ap.add_argument('--limit',type=int,default=450)
    ap.add_argument('--all-homes',action='store_true')
    args=ap.parse_args()
    rng=random.Random(406)
    best,rank=args.cap,()
    begin=time.monotonic()
    for path in args.paths:
        p,_=ea.parse_ir_to_ssa(path.read_text())
        screen=Screen(p,8)
        totals=Counter()
        for root,peers in [(30,(7,3,11,15)),(29,(7,3,11,15)),(7,(30,29,11,15)),(3,(30,29,31,28))]:
            stats=Counter()
            choices=list(trial_routes(screen,root,peers,args.radius,best,stats,args.all_homes))
            rng.shuffle(choices)
            choices.sort(key=lambda x:(x[0],-len(set(x[1][root][1]))))
            stats['survived']=len(choices)
            seen=set()
            for lb,routes in choices:
                if lb>best*SCALE or stats['allocated']>=args.limit:
                    break
                for order in (routes,dict(reversed(list(routes.items())))):
                    trace=rebuild(p,order)
                    if trace is None or tuple(trace.ops) in seen or stats['allocated']>=args.limit:
                        continue
                    stats['allocated']+=1
                    seen.add(tuple(trace.ops))
                    addr,cost,exact=allocate(trace,root,best,.75)
                    if addr is None:
                        stats['cutoff' if cost<10**9 else 'unresolved']+=1
                        continue
                    assert cost*SCALE>=lb
                    _,cs,us=input_routes(trace)
                    a,b=cs[root]
                    homes=[addr[root],addr[trace.ops[a].dest],addr[trace.ops[b].dest]]
                    tier=tuple(map(ea.addr_cost,homes))
                    assert tier[0]>tier[1]>tier[2]
                    quality=(len(set(routes[root][1])), b-a)
                    stats[cost,exact]+=1
                    if exact and (cost<best or cost==best and quality>rank):
                        ir=ea.emit_ir_from_ssa(trace,addr)
                        assert ea.verify_and_score_ir(ir)==cost
                        (WORK/f'{args.label}.ir').write_text(ir)
                        (WORK/f'{args.label}.recipe').write_text(repr((str(path),root,order,cost))+'\n')
                        print('witness',cost,path,root,order,homes,tier,(a,b),lb/SCALE,flush=True)
                        best,rank=cost,quality
            totals.update(stats)
            print('root',root,path,dict(stats),round(time.monotonic()-begin,2),flush=True)
        print('summary',path,dict(totals),flush=True)


if __name__=='__main__':
    main()

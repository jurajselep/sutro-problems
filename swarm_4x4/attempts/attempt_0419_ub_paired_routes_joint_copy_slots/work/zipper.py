"""Joint B[3,0] capture and B[3,1] product/add handoff."""
import argparse
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
import random
import time

from packet import ATTEMPTS, WORK, allocate, candidate, ea, make_case


def insert(order, block, gap):
    return order[:gap] + tuple(block) + order[gap:]


def menus(case, mode):
    a,b,root,readers,nodes,cuts,span,outs,loc = case
    if root != 29 or len(readers) != 4:
        return
    peer = next(v for v,o in nodes.items() if o.code=='copy' and o.srcs==(28,) and v > a)
    peer_products = tuple(v for v,o in nodes.items() if o.code=='mul' and peer in o.srcs)
    if len(peer_products) != 4:
        return
    chains = {}
    for v in sorted(readers | set(peer_products)):
        chain = [v]
        while chain[-1] not in outs:
            uses = [x for x,o in nodes.items() if chain[-1] in o.srcs]
            if len(uses)!=1 or nodes[uses[0]].code != 'add':
                return
            chain.extend(uses)
        chains[v] = tuple(chain)
    donor = set(v for k in readers for v in chains[k])
    peer_adds = set(v for k in peer_products for v in chains[k][1:])
    prefix = tuple(v for v in nodes if v < min(donor))
    tail = tuple(v for v in nodes if v >= min(donor) and v not in donor)
    comp = next((v for v in readers if loc[v]!=1 and len(chains[v])==2),None)
    if comp is None:
        return
    assert tail[:tail.index(peer)] == (), tail
    tail = tail[1:]
    if mode == 'capture':
        # Enumerate all donor product permutations and split each dependent chain.
        # Put the competing addition in the same packet as its product.
        for order in permutations(sorted(readers)):
            for mask in range(8):
                front = []
                back = []
                for i,v in enumerate(x for x in order if x != comp):
                    n = 2 if mask>>i & 1 else 1
                    front.append((v,chains[v][:n]))
                    if chains[v][n:]:
                        back.append(chains[v][n:])
                packets = dict([*front, (comp, chains[comp])])
                for ts in permutations(back):
                    panel = sum((packets[v] for v in order),()) + sum(ts,())
                    for i in range(len(panel)+1):
                        if i==panel.index(comp)+1:
                            continue
                        yield prefix+insert(panel,[peer],i)+tail
    else:
        # Put a B[3,0] multiplication and its additions directly at a handoff
        # boundary. Try every choice of the peer product and donor ordering.
        for order in permutations(sorted(readers)):
            for width in (0,1,3):
                front = sum((chains[v] if v==comp else chains[v][:1+width] for v in order),())
                back = sum((chains[v][1+width:] for v in order if v!=comp),())
                panel = front+back
                for p in peer_products:
                    for block in ((peer,p), (peer,*chains[p])):
                        rest = tuple(v for v in tail if v not in block)
                        for i in range(len(panel)+1):
                            if i==panel.index(comp)+1:
                                continue
                            yield prefix+insert(panel,block,i)+rest


def run():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed')
    ap.add_argument('mode',choices=['capture','zip'])
    ap.add_argument('--seconds',type=float,default=80)
    ap.add_argument('--cap',type=int,default=666)
    ap.add_argument('--shard',type=int,default=0)
    ap.add_argument('--shards',type=int,default=1)
    args=ap.parse_args()
    path=next(ATTEMPTS.glob('attempt_'+args.seed+'*/candidate/best_4x4.ir'))
    stats=Counter()
    stop=time.monotonic()+args.seconds
    seen=set()
    best=(args.cap+1,0)
    rng=random.Random(419)
    for case in make_case(path):
        if case[2]!=29:
            continue
        orders=sorted(set(menus(case,args.mode)))
        rng.shuffle(orders)
        print('menu',len(orders),flush=True)
        for j,order in enumerate(orders):
            if j%args.shards!=args.shard:
                continue
            if time.monotonic()>stop:
                break
            stats['orders']+=1
            for p,eligible,raw,shrink,cuts in candidate(case,order):
                ids={o.dest:i for i,o in enumerate(raw,32)}
                n,birth,end,*_=ea.extract_liveness_and_cliques(p)
                comp=next(i for i in eligible if raw[i-32].dest in case[3]) if any(raw[i-32].dest in case[3] for i in eligible) else None
                if comp is None or end[comp]-birth[comp]!=1:
                    continue
                key=(tuple(p.ops),comp)
                if key in seen:
                    continue
                seen.add(key)
                addr,cost,exact=allocate(p,cutoff=min(args.cap,best[0]),eligible=(comp,),time_limit=.35)
                stats[cost if addr is not None else ('cutoff' if cost<10**9 else 'unknown')]+=1
                if addr is None or (cost,-shrink)>=best:
                    continue
                best=cost,-shrink
                ir=ea.emit_ir_from_ssa(p,addr)
                assert ea.verify_and_score_ir(ir)==cost and addr[comp]==1
                d=dict(seed=str(path),replicas=case[:3],readers=sorted(case[3]),shrink=shrink,cuts=cuts,
                      hits=[raw[comp-32].dest],cost=cost,exact=exact,order=order,
                      locations={o.dest:addr[i] for i,o in enumerate(raw,32)})
                name=f'{args.mode}_{args.seed}_{args.shard}'
                (WORK/(name+'.ir')).write_text(ir)
                (WORK/(name+'.txt')).write_text(repr(d)+'\n')
                print({k:v for k,v in d.items() if k not in ('order','locations')},flush=True)
    print('finish',dict(stats),flush=True)

if __name__=='__main__':
    run()

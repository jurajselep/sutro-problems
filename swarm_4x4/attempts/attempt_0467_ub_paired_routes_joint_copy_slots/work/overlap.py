"""Search overlapping relay/final lifetimes, including copy-before-relay reads."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import time

from packet import ea, input_routes, packets, rebuild
from wide import SCALE, Screen
import numpy as np
from pin import allocate, handoffs as possible_handoffs


def candidates(screen, root, window, mode, descending=False):
    reads = [i for i,_ in screen.uses[root]]
    for part in product(range(3),repeat=4):
        if 1 not in part or part.count(2)<2:
            continue
        if mode == 'joint' and 0 not in part:
            continue
        first_relay = min(i for i,k in zip(reads,part) if k==1)
        last_relay = max(i for i,k in zip(reads,part) if k==1)
        first_final = min(i for i,k in zip(reads,part) if k==2)
        earliest = min(first_relay,first_final)
        slots = [(a,b) for a in range(max(0,earliest-window),earliest+1)
                 for b in range(max(a,first_final-window),min(last_relay,first_final)+1)
                 if a<b and (mode!='early' or b<=first_relay)]
        if slots:
            g = np.array(slots).T
            yield slots,part,fees(screen,root,part,g,descending)


def fees(screen, root, part, gaps, descending=False):
    """Charge the incumbent cuts; copy-only subslots are left unpriced."""
    reads=[i for i,_ in screen.uses[root]]
    if not len(gaps):
        gaps=np.empty((0,1),dtype=int)
    n=gaps.shape[1]
    result=[]
    for p,old,offset in zip(screen.prefixes,screen.fixed,screen.offsets):
        cost=np.full(n,offset-old[root])
        for k in range(len(gaps)+1):
            birth = 0 if k==0 else gaps[k-1]
            end = max((i+1 for i,v in zip(reads,part) if v==k),default=0)
            if k<len(gaps):
                end = np.maximum(end,gaps[k])
            weight = part.count(k)+(k<len(gaps))
            stage=p[end]-p[birth]+SCALE*weight*screen.tier
            if descending:
                if k==0:
                    route=stage
                else:
                    suffix=np.minimum.accumulate(route[...,::-1],axis=-1)[...,::-1]
                    route=stage+np.concatenate((suffix[...,1:],np.full_like(suffix[...,:1],10**12)),axis=-1)
            else:
                cost += stage.min(axis=-1)
        if descending:
            cost += route.min(axis=-1)
        result.append(cost)
    return np.array(result).T


def neighbors(screen, root, part, window):
    peers = set()
    for (pos,_),home in zip(screen.uses[root],part):
        if not home:
            continue
        peer = next((screen.roots.get(v) for v in screen.program.ops[pos].srcs
                     if screen.roots.get(v)!=root),None)
        if peer is not None and len(screen.copies[peer])==1:
            peers.add(peer)
    yield None,np.array([screen.offsets])
    for peer in sorted(peers):
        reads=[i for i,_ in screen.uses[peer]]
        old = screen.copies[peer][0]
        for part in product(range(2),repeat=4):
            if 1 not in part:
                yield (peer,(),part),fees(screen,peer,part,())
                continue
            first=min(i for i,k in zip(reads,part) if k==1)
            for b in sorted(set(range(max(0,first-window),first+1)) | ({old} if old<=first else set())):
                yield (peer,(b,),part),fees(screen,peer,part,np.array([[b]]))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('source',type=Path)
    ap.add_argument('label')
    ap.add_argument('--roots',nargs='+',type=int,default=[28,29,30,31])
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('--seconds',type=int,default=120)
    ap.add_argument('--window',type=int,default=6)
    ap.add_argument('--radius',type=int,default=6)
    ap.add_argument('--mode',choices=['early','joint','overlap'],default='early')
    ap.add_argument('--paired',action='store_true')
    ap.add_argument('--pin',action='store_true')
    ap.add_argument('--descending',action='store_true')
    args=ap.parse_args()
    start=time.monotonic()
    rng=random.Random(467)
    base,_=ea.parse_ir_to_ssa(args.source.read_text())
    orders=[(None,root,base) for root in args.roots]
    additional=[(move,root,p) for root in args.roots for move,p in packets(base,root,args.radius,args.paired)]
    rng.shuffle(additional)
    orders.extend(additional)
    counts=Counter()
    order_keys=set()
    seen=set()
    best=args.cap
    rank=()
    for move,root,program in orders:
        if time.monotonic()-start>args.seconds:
            break
        key=(root,tuple(program.ops))
        if key in order_keys:
            continue
        order_keys.add(key)
        screen=Screen(program,8)
        counts['orders'] += 1
        for slots,part,price in candidates(screen,root,args.window,args.mode,args.descending):
            if time.monotonic()-start>args.seconds:
                break
            for repair,peer_price in neighbors(screen,root,part,2):
                floors=(price+peer_price-screen.offsets).max(axis=1)
                counts['projected']+=len(floors)
                for i in np.flatnonzero(floors<=best*SCALE):
                    edits={root:(slots[i],part)}
                    if repair:
                        peer,gap,partition=repair
                        edits[peer]=(gap,partition)
                    for route in (edits,dict(reversed(list(edits.items())))):
                        trace=rebuild(program,route)
                        key=(root if args.pin or args.descending else None,tuple(trace.ops),trace.outputs)
                        if key in seen:
                            continue
                        seen.add(key)
                        if args.pin or args.descending:
                            _,copies,uses=input_routes(trace)
                            pins=list(possible_handoffs(trace,root,copies,uses)) if args.pin else [()]
                            if not pins:
                                counts['no_adjacent_relay_add']+=1
                                continue
                            chain=[root]+[trace.ops[c].dest for c in copies[root]] if args.descending else ()
                            outcomes=[allocate(trace,pair,best,chain) for pair in pins]
                            counts['pinned_pairs']+=len(outcomes)
                            feasible=[outcome for outcome in outcomes if outcome[0] is not None]
                            if feasible:
                                addr,score,exact=min(feasible,key=lambda x:x[1])
                            elif all(outcome[2] for outcome in outcomes):
                                addr,score,exact=None,best+1,True
                            else:
                                addr,score,exact=None,10**9,False
                        else:
                            addr,score,exact=ea.solve_tier_exact(trace,cutoff=best+1,max_tier=8,time_limit=.9)
                        if not addr:
                            counts['excluded' if exact or best<score<10**9 else 'unresolved']+=1
                            continue
                        assert score*SCALE>=floors[i]
                        counts[score,exact]+=1
                        _,copies,uses=input_routes(trace)
                        homes=[addr[root]]+[addr[trace.ops[c].dest] for c in copies[root]]
                        second=copies[root][1]
                        reads=[p for p,_ in uses[root]]
                        handoffs=[]
                        for p,k in zip(reads,part):
                            if k==1 and p+1<len(trace.ops) and trace.ops[p].dest in trace.ops[p+1].srcs:
                                handoffs.append((p,addr[trace.ops[p].dest],addr[trace.ops[p+1].dest]))
                        quality=(len(set(part)),len(set(map(ea.addr_cost,homes))),any(x==y==1 for _,x,y in handoffs),
                                 bool(move),bool(repair),sum(second<p for p,k in zip(reads,part) if k==1))
                        if exact and (score<best or (score==best and quality>rank)):
                            best,rank=score,quality
                            ir=ea.emit_ir_from_ssa(trace,addr)
                            assert ea.verify_and_score_ir(ir)==score
                            directory=Path(__file__).resolve().parent
                            recipe=(str(args.source),move,root,route,score,homes,handoffs,args.pin,args.descending)
                            (directory/f'{args.label}.ir').write_text(ir)
                            (directory/f'{args.label}.recipe').write_text(repr(recipe)+'\n')
                            print('witness',recipe,flush=True)
        if counts['orders']%25==0:
            print('progress',dict(counts),round(time.monotonic()-start,1),flush=True)
    print('summary',len(seen),dict(counts),round(time.monotonic()-start,1),flush=True)


if __name__=='__main__':
    main()

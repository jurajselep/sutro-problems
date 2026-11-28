"""Price and exactly color route changes for operands sharing the final-copy handoff."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys
import time

import numpy as np

from relay_probe import ea, input_routes, rebuild, WORK
from price import SCALE, Screen


def locations(screen, root, partition, radius):
    reads = [i for i,_ in screen.uses[root]]
    hops = max(partition)
    slots = []
    for hop in range(1,hops+1):
        first = min(i for i,k in zip(reads,partition) if k >= hop)
        slots.append(sorted(set(range(max(0,first-radius),first+1)) |
                            {g for g in screen.copies[root] if g <= first}))
    for gaps in product(*slots):
        if hops == 2:
            early = min(i for i,k in zip(reads,partition) if k == 1)
            if not gaps[0] <= early < gaps[1]:
                continue
        yield gaps


def fees(screen, root, partition, gaps, descending=False):
    reads = [i for i,_ in screen.uses[root]]
    stages = []
    hops = len(gaps)
    prefixes = np.stack(screen.prefixes,axis=1)
    for k in range(hops+1):
        birth = gaps[k-1] if k else np.zeros(gaps.shape[1],dtype=int)
        use = [i+1 for i,s in zip(reads,partition) if s == k]
        end = np.maximum(max(use,default=0),gaps[k] if k<hops else 0)
        reads_count = len(use) + (k<hops)
        stages.append(prefixes[end] - prefixes[birth] + SCALE*reads_count*screen.tier)
    if descending:
        # Tier choices strictly decrease along the path. Min-plus recurrence.
        suffix = stages[0]
        for stage in stages[1:]:
            minima = np.minimum.accumulate(suffix[...,::-1],axis=-1)[...,::-1]
            suffix = stage + np.concatenate([minima[...,1:],np.full_like(minima[...,:1],10**12)],axis=-1)
        value = suffix.min(axis=-1)
    else:
        value = sum(a.min(axis=-1) for a in stages)
    return value - np.stack(screen.fixed)[:,root]


def menus(screen, root, options, radius, descending=False):
    edits, batches = [], []
    for part in options:
        gaps = list(locations(screen,root,part,radius))
        if not gaps:
            continue
        edits.extend((g,part) for g in gaps)
        batches.append(fees(screen,root,part,np.asarray(gaps,dtype=int).T,descending))
    return edits,np.concatenate(batches,axis=0)


def screen_cases(screen, radius, cap, desc, counts):
    offsets = np.asarray(screen.offsets)
    partitions = [p for p in product(range(3),repeat=4)
                  if p[-1]==2 and 1 in p and p.count(2)>=2]
    peer_options = [p for p in product(range(2),repeat=4) if 1 in p]
    peer_options.append((0,)*4)
    peers = {}
    for r, us in enumerate(screen.uses):
        if len(us) != 4:
            continue
        original = [i for i,_ in us]
        for part in partitions:
            early = original[part.index(1)]
            late = original[part.index(2)]
            if early >= late:
                continue
            rr, rf = menus(screen,r,[part],radius,desc)
            # A control route plus joint reroutes of the opposite operand at the
            # first final-copy read. No independently chosen neighboring root.
            s = next((s for s, group in enumerate(screen.uses)
                      if s != r and len(group)==4 and any(i==late for i,_ in group)),None)
            if s not in peers:
                if s is None:
                    peers[s] = ([None],np.zeros((1,len(offsets)),dtype=np.int64))
                else:
                    route, deltas = menus(screen,s,peer_options,radius)
                    peers[s] = ([None]+route,np.vstack((np.zeros(len(offsets),dtype=np.int64),deltas)))
            sr,sf = peers[s]
            floors = (rf[:,None,:]+sf[None,:,:]+offsets).max(axis=-1)
            counts['projected'] += floors.size
            for i,j in zip(*np.nonzero(floors <= cap*SCALE)):
                edits = {r: rr[i]}
                if sr[j] is not None:
                    edits[s] = sr[j]
                yield int(floors[i,j]),r,edits


def main():
    p = argparse.ArgumentParser()
    p.add_argument('label')
    p.add_argument('paths',nargs='+',type=Path)
    p.add_argument('--cap',type=int,default=665)
    p.add_argument('--radius',type=int,default=3)
    p.add_argument('--limit',type=int,default=350)
    p.add_argument('--descending',action='store_true')
    p.add_argument('--moves',type=int,default=0)
    args = p.parse_args()
    if args.descending:
        sys.path.append(str(next(WORK.parents[1].glob('attempt_0340*/work'))))
        from ordered_tiers import allocate
    rng = random.Random(406)
    best,rank = args.cap,()
    start = time.monotonic()
    for path in args.paths:
        seed,_ = ea.parse_ir_to_ssa(path.read_text())
        orders = [(None,seed)]
        if args.moves:
            _,_,uses = input_routes(seed)
            moves = {(a,a+delta) for r in (7,11,15,28,29,30,31) for a,_ in uses[r]
                     if a>=74 for delta in (-5,-4,-3,-2,-1,1,2,3,4,5) if 0<=a+delta<len(seed.ops)}
            moves = sorted(moves)
            rng.shuffle(moves)
            for a,b in moves:
                op_order = list(seed.ops)
                op_order.insert(b,op_order.pop(a))
                available = set(range(32))
                for op in op_order:
                    if not set(op.srcs) <= available:
                        break
                    available.add(op.dest)
                else:
                    q = ea.canonicalize_ssa(ea.SSAProgram(op_order,seed.outputs))
                    orders.append(((a,b),q))
                if len(orders)>args.moves:
                    break
        seen = set()
        global_counts = Counter()
        for movement,base in orders:
            counts = Counter()
            screen = Screen(base,8)
            carry = list(screen_cases(screen,args.radius,best,args.descending,counts))
            counts['survivors'] = len(carry)
            rng.shuffle(carry)
            carry.sort(key=lambda item:(item[0],-len(set(item[2][item[1]][1]))))
            for floor,root,edits in carry:
                if floor>best*SCALE or counts['allocated']>=args.limit:
                    break
                for route in (edits,dict(reversed(list(edits.items())))):
                    trace = rebuild(base,route)
                    if counts['allocated']>=args.limit or trace is None or tuple(trace.ops) in seen:
                        continue
                    seen.add(tuple(trace.ops))
                    counts['allocated']+=1
                    if args.descending:
                        addr,score,exact = allocate(trace,root,best,.8)
                    else:
                        addr,score,exact = ea.solve_tier_exact(trace,max_tier=8,cutoff=best+1,time_limit=.8)
                    if addr is None:
                        counts['cutoff' if score<10**9 else 'unresolved']+=1
                        continue
                    assert score*SCALE>=floor
                    _,copies,reads = input_routes(trace)
                    a,b = copies[root]
                    homes = [addr[root],addr[trace.ops[a].dest],addr[trace.ops[b].dest]]
                    tiers = tuple(map(ea.addr_cost,homes))
                    quality = (len(set(edits[root][1])), len(set(tiers)), tiers[0]>tiers[1]>tiers[2],
                               len(edits),b-a)
                    counts[(score,exact)]+=1
                    if exact and (score<best or (score==best and quality>rank)):
                        ir = ea.emit_ir_from_ssa(trace,addr)
                        assert ea.verify_and_score_ir(ir)==score
                        (WORK/f'{args.label}.ir').write_text(ir)
                        (WORK/f'{args.label}.recipe').write_text(repr((str(path),movement,root,route,score))+'\n')
                        print('witness',score,path,movement,root,route,homes,tiers,(a,b),[i for i,_ in reads[root]],floor/SCALE,flush=True)
                        best,rank=score,quality
            global_counts.update(counts)
            print('order',path,movement,dict(counts),round(time.monotonic()-start,2),flush=True)
        print('summary',path,dict(global_counts),flush=True)

if __name__=='__main__':
    main()

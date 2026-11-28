"""Reprice local old-layer/capture event slides around the cheapest paired packets."""
import argparse
from collections import Counter
import random
import time

import numpy as np

from boundary import FreePrices
from budget_master import SCALE, enumerate_routes, solve
from search_scipy import Model, W, dyadic_bound, search
from semantic_scout import Trace, Transport, shape


def early_rows(trace):
    result = []
    for c in (1, 2):
        first = min(i for i,k in enumerate(trace.order) if ('B',3,c) in trace.ops[k][1])
        extra = {k[1] for k in trace.order[:first]
                 if k[1]%4==c and k[1]<12 and k[2] & 4 and k[2].bit_count()>1}
        assert len(extra)==1
        result.append(extra.pop())
    return result


def legal_moves(trace, order, outputs):
    # Preserve both changed previous-layer reductions before the first
    # read of their B[3,*] input and leave the leading k=0,1 trace alone.
    sources = {k for k in order[42:103] if k[1] in outputs
               or (k[2] == 4 and k[1]%4 in (1,2))
               or (k[2] == 8 and k[1]%4 in (1,2))}
    for i,k in enumerate(order):
        if k not in sources:
            continue
        for j in range(max(44,i-7),min(103,i+8)):
            if i == j:
                continue
            moved = order[:]
            moved.insert(j,moved.pop(i))
            if not trace.legal(moved,trace.ops):
                continue
            index={s:at for at,s in enumerate(moved)}
            for row in outputs:
                capture = min(index[s] for s in moved if ('B',3,row%4) in trace.ops[s][1])
                preconsume = min(index[s] for s in moved if s[1]==row
                                 and s[2] & 4 and s[2].bit_count()>1)
                if preconsume >= capture:
                    break
            else:
                yield moved


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--branches',type=int,default=100)
    p.add_argument('--seconds',type=int,default=160)
    args=p.parse_args()
    rng=random.Random(313)
    start=time.monotonic()
    old=next(W.parent.parent.glob('attempt_0255*/work'))
    swapped=Trace(old/'pairs_000_seed.ir')
    swapped_price=np.load(old/'free_gap_calibrated.npz')
    guide0=FreePrices(swapped.order,swapped_price['prices'],int(swapped_price['scale']))
    aux=Trace(W/'press_full_040_baseline.ir')
    aux_price=np.load(W/'free_gap_calibrated.npz')
    guide1=FreePrices(aux.order,aux_price['prices'],int(aux_price['scale']))
    guides=(guide0,guide1)
    pool=[]
    seen=set()
    counts=Counter()
    for tag in ('press_full_040','press_full_103','press_full_179','press_full_116'):
        seed=W/f'{tag}_baseline.ir'
        trace=Trace(seed)
        outputs=early_rows(trace)
        base=Model(seed,shape(seed))
        guide=Transport(base,trace.order,np.load(W/f'{tag}_dual.npy'))
        orders=list(legal_moves(trace,trace.order,outputs))
        first=orders[:]
        rng.shuffle(first)
        for anchor in first[:24]:
            second=list(legal_moves(trace,anchor,outputs))
            rng.shuffle(second)
            orders.extend(second[:15])
        for order in orders:
            sig=tuple((k,trace.ops[k]) for k in order)
            if sig in seen or order==trace.order:
                continue
            seen.add(sig)
            counts['screened']+=1
            floor=max(g.bound(order,trace.ops,trace) for g in guides)
            if floor>args.cap:
                counts['free gap']+=1
                continue
            dist=sum(a!=b for a,b in zip(order,trace.order))
            pool.append((floor,dist,tag,order,trace,guide))
    print('screen',dict(counts),flush=True)
    pool.sort(key=lambda row: (abs(args.cap-.35-row[0]),row[1]))
    for i,(floor,dist,tag,order,trace,guide) in enumerate(pool[:args.branches]):
        if time.monotonic()-start>args.seconds:
            break
        label=f'refine_{args.cap}_{i:03}'
        seed=W/f'refine_{args.cap}_current.ir'
        ir=trace.emit(order,trace.ops)
        seed.write_text(ir)
        extra=shape(seed)
        m=Model(seed,extra)
        warms=[g.warm(m,order) for g in guides]+[guide.move(m,order,.1),guide.move(m,order,.9)]
        warm=max(warms,key=lambda p:dyadic_bound(m,p,3)[0])
        print('trial',label,tag,'screen',floor,'displacement',dist,flush=True)
        bound,_,_=search(seed,extra,3,75,label,warm=warm,cutoff=args.cap)
        counts['repriced']+=1
        if bound>args.cap+1e-6:
            counts['slotted']+=1
            continue
        path=W/f'{label}_dual.npy'
        num,ready,trunc=enumerate_routes(m,np.load(path) if path.exists() else warm,3,args.cap,4000)
        print('menu',label,num,SCALE,ready,trunc,len(m.columns),flush=True)
        if ready and solve(m,args.cap,8,label,focus=(29,30),minimize_copies=True):
            (W/f'{label}_arithmetic.ir').write_text(ir)
            counts['integral']+=1
            break
    print('summary',dict(counts),'elapsed',round(time.monotonic()-start,3),flush=True)


if __name__=='__main__':
    main()

"""Reassociate one reduction while preserving the routed two-product handoff."""
import argparse
from collections import Counter
from functools import lru_cache
import random
import time

import numpy as np

from bridge506 import constraints
from budget_master import enumerate_routes
from crossings import guides
from handoff import lp_prices
from integral import select
from search_scipy import Model, W, dyadic_bound
from semantic_scout import Trace, Transport

P, Q = ('C',13,8), ('C',12,8)
SHARED, CAPTURE = ('A',3,3), ('B',3,0)


@lru_cache(None)
def trees(mask):
    if mask.bit_count()==1:
        return ((),)
    result=[]
    sub=(mask-1)&mask
    while sub:
        peer=mask^sub
        if sub<peer:
            for left in trees(sub):
                for right in trees(peer):
                    result.append(left+right+((mask,sub,peer),))
        sub=(sub-1)&mask
    return tuple(result)


def permutations_of_reduction(trace, output, relax):
    original = trace.order
    pos = {k:i for i,k in enumerate(original)}
    target = [k for k in original if k[1]==output and trace.ops[k][0]=='add']
    base = [k for k in original if k not in target]
    locations=[pos[k] for k in target]
    for shape in trees(15):
        ops = {k:v for k,v in trace.ops.items() if k not in target}
        definitions = [(('C',output,m),(('C',output,l),('C',output,r))) for m,l,r in shape]
        ops.update((root,('add',sources)) for root,sources in definitions)
        reduced = [key for key,sources in definitions if P in sources]
        r = reduced[0] if reduced else ('C',13,15)
        def place(order, remaining):
            if not remaining:
                if order.index(r)==order.index(P)+1 and order.index(Q)==order.index(r)+1:
                    yield order,ops,r
                return
            (root,srcs),*rest = remaining
            earliest=max(order.index(src) for src in srcs)+1
            if root==r:
                options=[order.index(P)+1] if earliest<=order.index(P)+1 else []
            else:
                follows = order.index(P)+1
                precedes = order.index(Q)
                anchors = [at for old in locations for at in range(max(earliest,old-relax),min(old+relax+1,len(order)+1))]
                options=[at for at in sorted(set([earliest,len(order),*anchors]))
                         if not follows<=at<=precedes]
            for at in options:
                yield from place(order[:at]+[root]+order[at:],rest)
        yield from place(base,definitions)


def slides(trace, radius):
    original=trace.order
    center=original.index(P)
    reduction=('C',13,15)
    left=max(0,center-radius)
    right=min(len(original),center+radius+1)
    for i in range(left,right):
        for j in range(left,right):
            if i==j or original[i] in (P,Q,reduction):
                continue
            order=original.copy()
            order.insert(j,order.pop(i))
            yield order,trace.ops,reduction


def main():
    cmd=argparse.ArgumentParser()
    cmd.add_argument('--cap',type=int,default=664)
    cmd.add_argument('--seconds',type=int,default=100)
    cmd.add_argument('--target',default='13,12,8,4,0')
    cmd.add_argument('--relax',type=int,default=2)
    cmd.add_argument('--slots',type=int,default=2)
    cmd.add_argument('--start-slot',type=int,default=0)
    cmd.add_argument('--atier',type=int,default=2)
    cmd.add_argument('--width',type=int,default=2)
    cmd.add_argument('--slide',type=int,default=0)
    cmd.add_argument('--label',default='trees')
    opts=cmd.parse_args()
    start=time.monotonic()
    seed=W/'lp9_9_order.ir'
    trace=Trace(seed)
    original_ops=trace.ops
    base=Model(seed,Counter({i:2 for i in range(113)}))
    guide=Transport(base,trace.order,np.load(W/'lp9_9_prices.npy'))
    free_guides=list(guides())
    counts=Counter()
    seen=set()
    rng=random.Random(506)
    all_cases=[]
    for output in ([13] if opts.slide else map(int,opts.target.split(','))):
        subtotal=[]
        variants=slides(trace,opts.slide) if opts.slide else permutations_of_reduction(trace,output,opts.relax)
        for order,ops,reduction in variants:
            key=tuple((k,ops[k]) for k in order)
            if key not in seen and trace.legal(order,ops):
                subtotal.append((order,ops,reduction,output))
                seen.add(key)
        rng.shuffle(subtotal)
        all_cases.extend(subtotal)
    scratch=W/f'{opts.label}_current.ir'
    for order,ops,reduction,output in all_cases:
        if time.monotonic()-start > opts.seconds:
            break
        counts['processed']+=1
        if max(g.bound(order,ops,trace) for g in free_guides)>opts.cap:
            counts['free_excluded']+=1
            continue
        ir=trace.emit(order,ops)
        if ir is None:
            counts['peak']+=1
            continue
        scratch.write_text(ir)
        model=Model(scratch,Counter({i:opts.slots for i in range(113)}))
        trace.ops=ops
        try:
            constraints(model,trace,order,SHARED,CAPTURE,P,Q,reduction,
                        'partial-first',0,opts.atier,'product',opts.start_slot)
        finally:
            trace.ops=original_ops
        prices=[g.warm(model,order) for g in free_guides]
        prices.extend(guide.move(model,order,mix) for mix in (.0,.5,1.))
        warm=max(prices,key=lambda p:dyadic_bound(model,p,opts.width)[0])
        prices,bound,it,stage=lp_prices(model,warm,opts.width,opts.cap,36)
        ident=f'{opts.label}_{counts["processed"]}'
        print('price',ident,output,bound,it,stage,flush=True)
        if bound>opts.cap:
            counts['slot_excluded']+=1
            continue
        _,ready,truncated=enumerate_routes(model,prices,opts.width,opts.cap,4300)
        counts['truncated']+=bool(truncated)
        counts['integral']+=ready
        (W/f'{ident}_order.ir').write_text(ir)
        if ready and select(model,opts.cap,ident,lambda r,p:True,seconds=8):
            counts['witness']+=1
            break
    print('summary',opts.label,len(all_cases),dict(counts),round(time.monotonic()-start,3),flush=True)


if __name__=='__main__':
    main()

"""Look for cost 664 by jointly pre-reducing one output in each late B panel."""
import argparse
from collections import Counter
import itertools
import random
import time

from boundary import *

def replace_packet(trace, order, ops, output, choice, depth, rng):
    # Each previous-layer packet consumes the k=2 product ahead of its k=3 product.
    terms = [('C', output, 1 << k) for k in range(4)]
    a,b,c,d = terms
    if depth == 3:
        # Preserve the existing ((k=0 + k=1) + k=2) reduction.
        add = ('C',output,7)
        assert add in ops
        prior = ('C',output,3)
        at = order.index(add)
        order = [v for v in order if v != add]
        panel = ('B',3,output%4)
        cap = min(i for i,k in enumerate(order) if panel in ops[k][1])
        earliest = max(order.index(prior),order.index(c))+1
        positions = [i for i in range(earliest,cap+1) if i != at]
        if not positions:
            return None
        loc = rng.choice(positions)
        order.insert(loc,add)
        return order,ops
    if choice:
        a,b = b,a
    first = ('C',output,a[2]|4)
    second_mask = 7 if depth == 2 else b[2]|8
    second = ('C',output,second_mask)
    final = ('C',output,15)
    removed = [x for x in order if x[1] == output and x[2].bit_count()>1]
    assert len(removed)==3
    cut = min(order.index(s) for s in removed if order.index(s)>order.index(d))
    after = next((v for v in order[cut:] if v not in removed),None)
    order = [v for v in order if v not in removed]
    ops = {k:v for k,v in ops.items() if k not in removed}
    ops[first] = 'add',(a,c)
    ops[second] = ('add',(first,b)) if depth == 2 else ('add',(b,d))
    ops[final] = ('add',(second,d)) if depth == 2 else ('add',(first,second))
    panel = ('B',3,output%4)
    capture = min(i for i,k in enumerate(order) if panel in ops[k][1])
    earliest = max(order.index(a),order.index(c))+1
    if earliest>capture:
        return None
    # Put each packet before its panel's first read. Explore the boundaries
    # where a load can overwrite the previous layer's newly dead value.
    loc = rng.choice([earliest,capture,max(earliest,capture-1),
                      rng.randint(earliest,capture)])
    order.insert(loc,first)
    if depth == 2:
        capture += 1
        lo = max(order.index(b),loc)+1
        order.insert(rng.choice([lo,capture,max(lo,capture-1),rng.randint(lo,capture)]),second)
    else:
        lo = max(order.index(b),order.index(d))+1
        hi = max(lo,order.index(after) if after is not None else len(order))
        order.insert(rng.choice([lo,hi]),second)
    lo = max(order.index(s) for s in ops[final][1])+1
    hi = max(lo,order.index(after) if after is not None else len(order))
    order.insert(rng.choice([lo,hi]),final)
    return order,ops

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--count',type=int,default=400)
    p.add_argument('--finalists',type=int,default=40)
    p.add_argument('--cutoff',type=int,default=664)
    p.add_argument('--preserve',action='store_true')
    p.add_argument('--rerank',type=float,default=.75)
    p.add_argument('--label',default='press')
    p.add_argument('--trial-time',type=float,default=140)
    args=p.parse_args()
    start=time.monotonic()
    rng=random.Random(313)
    old=next(W.parent.parent.glob('attempt_0255*/work'))
    paths=[W/'control.ir',old/'pairs_000_seed.ir',old/'late_seed.ir']
    traces=[Trace(path) for path in paths]
    late=np.load(old/'late_prices.npz')
    swapped=np.load(old/'free_gap_calibrated.npz')
    primary=np.load(next(W.parent.parent.glob('attempt_0060*/work/all_masks_certificate.npz')))
    prices=[
        FreePrices(traces[0].order,np.pad(primary['prices'].reshape(-1,7),((0,0),(0,1))),int(primary['scale'])),
        FreePrices(traces[1].order,swapped['prices'],int(swapped['scale'])),
        FreePrices(traces[2].order,late['prices'],int(late['scale'])),
    ]
    configs=list(itertools.product(range(3),(1,5,9),(2,6,10),range(2),range(2),(1,2),(1,2)))
    if args.preserve:
        packets_a=[(13,0,3)] + [(row,choice,depth) for row in (1,5,9) for choice,depth in itertools.product(range(2),(1,2))]
        packets_b=[(14,0,3)] + [(row,choice,depth) for row in (2,6,10) for choice,depth in itertools.product(range(2),(1,2))]
        configs=[(base,x,y,xc,yc,xd,yd) for base,(x,xc,xd),(y,yc,yd) in itertools.product(range(3),packets_a,packets_b) if xd==3 or yd==3]
    seen=set()
    pool=[]
    counts=Counter()
    for idx in range(args.count):
        if idx%len(configs)==0:
            rng.shuffle(configs)
        base,x,y,xc,yc,xd,yd=configs[idx%len(configs)]
        trace=traces[base]
        # Apply both edits, later panel first on alternate draws.
        packets=[(x,xc,xd),(y,yc,yd)]
        if rng.getrandbits(1): packets.reverse()
        order,ops=trace.order,trace.ops
        for out,choice,depth in packets:
            trial=replace_packet(trace,order,ops,out,choice,depth,rng)
            if trial is None:
                break
            order,ops=trial
        else:
            assert trace.legal(order,ops)
            sig=tuple((k,ops[k]) for k in order)
            if sig in seen:
                continue
            seen.add(sig)
            bound=max(prices[base].bound(order,ops,trace),
                      prices[1-base if base<2 else 1].bound(order,ops,trace))
            counts['distinct']+=1
            counts['over cap']+=bound>args.cutoff
            if bound<=args.cutoff:
                pool.append((bound,idx,base,order,ops,packets))
            if counts['distinct']%200==0:
                print('progress',idx,dict(counts),round(time.monotonic()-start,2),flush=True)
    print('screen',dict(counts),'min survivor',min((x[0] for x in pool),default=None),flush=True)
    # A small bound can indicate substantial change rather than a good order.
    # Prioritize orders close to the cutoff, then replay the lower-bound tail.
    pool.sort(key=lambda x: (abs(args.cutoff-args.rerank-x[0]),x[1]))
    for rank,(screen,idx,base,order,ops,packets) in enumerate(pool[:args.finalists]):
        if time.monotonic()-start>args.trial_time:
            break
        label=f'{args.label}_{rank:03}'
        seed=W/f'{args.label}_current.ir'
        ir=traces[base].emit(order,ops)
        if ir is None: continue
        seed.write_text(ir)
        extra=shape(seed)
        model=Model(seed,extra)
        warm=max((p.warm(model,order) for p in prices),key=lambda w:dyadic_bound(model,w,3)[0])
        print('reprice',label,'sample',idx,'base',base,'packets',packets,'screen',screen,flush=True)
        bound,_,_=search(seed,extra,3,65,label,warm=warm,cutoff=args.cutoff)
        if bound>args.cutoff+1e-6:
            continue
        saved=W/f'{label}_dual.npy'
        num,ready,trunc=enumerate_routes(model,np.load(saved) if saved.exists() else warm,3,args.cutoff,3000)
        print('route menu',label,num,SCALE,ready,trunc,len(model.columns),flush=True)
        if ready and solve(model,args.cutoff,8,label,diversify=True,focus=(29,30)):
            (W/f'{label}_arithmetic.ir').write_text(ir)
            break

if __name__=='__main__':
    main()

"""Move both old-layer reductions to a shared packet and price their new routes."""
from collections import Counter
import argparse
import itertools
import time

from boundary import FreePrices, W
from budget_master import SCALE, enumerate_routes, solve
from search_scipy import Model, dyadic_bound, search
from semantic_scout import Trace, shape
import numpy as np


def sources():
    old = next(W.parent.parent.glob('attempt_0255*/work'))
    for path in (W/'control.ir', old/'pairs_000_seed.ir',
                 next(W.parent.parent.glob('attempt_0292*/candidate/best_4x4.ir'))):
        trace = Trace(path)
        yield trace


def reorder(trace, scope):
    first = [('C',13,7),('C',14,7)]
    rest = [k for k in trace.order if k not in first]
    safe = max(rest.index(s) for k in first for s in trace.ops[k][1])+1
    readers = [k for k in rest if any(s in {('B',3,1),('B',3,2)} for s in trace.ops[k][1])]
    end = rest.index(readers[0])
    if scope == 'separate':
        legal = []
        original = [trace.order.index(k) for k in first]
        for packet in first:
            lo = max(rest.index(s) for s in trace.ops[packet][1])+1
            panel = ('B',3,packet[1]%4)
            hi = next(i for i,k in enumerate(rest) if panel in trace.ops[k][1])
            legal.append(range(lo,hi+1))
        for left in legal[0]:
            for right in legal[1]:
                for pair in sorted(set([tuple(sorted([(left,first[0]),(right,first[1])])),
                                        tuple(sorted([(left,first[0]),(right,first[1])],key=lambda x:(x[0],-x[1][1]))) ])):
                    order = list(rest)
                    for off,(at,k) in enumerate(pair):
                        order.insert(at+off,k)
                    if all(order.index(k)!=at for k,at in zip(first,original)):
                        yield order
    elif scope == 'adjacent':
        for at in range(safe,end+1):
            for first_pair in (first,first[::-1]):
                yield rest[:at]+first_pair+rest[at:]
    else:
        # Keep the two reductions close and allow the leading product in
        # either panel to appear early enough to compete for the freed space.
        for moved in readers:
            reduced = [k for k in rest if k != moved]
            previous = rest.index(moved)
            successor = min(reduced.index(k) for k in reduced if moved in trace.ops[k][1])
            product_earliest = max(safe,previous-8)
            for capture in range(product_earliest, min(successor,previous+2)+1):
                new = reduced[:capture]+[moved]+reduced[capture:]
                stop = next(i for i,k in enumerate(new)
                            if any(s in {('B',3,1),('B',3,2)} for s in trace.ops[k][1]))
                for at in range(max(safe,stop-4),stop+1):
                    for first_pair in (first,first[::-1]):
                        yield new[:at]+first_pair+new[at:]


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('scope', choices=('adjacent','interleave','separate'))
    cli.add_argument('--cap',type=int,default=664)
    cli.add_argument('--seconds',type=int,default=160)
    cli.add_argument('--finalists',type=int,default=400)
    args=cli.parse_args()

    traces=list(sources())
    old=next(W.parent.parent.glob('attempt_0255*/work'))
    primary=np.load(next(W.parent.parent.glob('attempt_0060*/work/all_masks_certificate.npz')))
    swapped=np.load(old/'free_gap_calibrated.npz')
    guides=[
        FreePrices(traces[0].order,np.pad(primary['prices'].reshape(-1,7),((0,0),(0,1))),int(primary['scale'])),
        FreePrices(traces[1].order,swapped['prices'],int(swapped['scale'])),
    ]
    seen={tuple(trace.order) for trace in traces}
    pool=[]
    counts=Counter()
    start=time.monotonic()
    for trace in traces:
        for order in reorder(trace,args.scope):
            key=tuple(order)
            if key in seen or not trace.legal(order,trace.ops):
                continue
            seen.add(key)
            bound=max(p.bound(order,trace.ops,trace) for p in guides)
            counts['distinct']+=1
            if bound>args.cap:
                counts['free gap']+=1
            else:
                pool.append((bound,order,trace))
    print('screen',dict(counts),len(pool),flush=True)
    pool.sort(key=lambda row: (sum(a!=b for a,b in zip(row[1],row[2].order)), abs(args.cap-.5-row[0])) if args.scope=='separate' else abs(args.cap-.5-row[0]))
    for rank,(bound,order,trace) in enumerate(pool[:args.finalists]):
        if time.monotonic()-start>args.seconds:
            break
        label=f'{args.scope}_{args.cap}_{rank:03}'
        seed=W/f'{args.scope}_{args.cap}_current.ir'
        ir=trace.emit(order,trace.ops)
        if ir is None:
            continue
        seed.write_text(ir)
        extra=shape(seed)
        m=Model(seed,extra)
        warm=max((g.warm(m,order) for g in guides),key=lambda p:dyadic_bound(m,p,3)[0])
        print('trial',label,'screen',bound,flush=True)
        b,_,_=search(seed,extra,3,65,label,warm=warm,cutoff=args.cap)
        counts['reprice']+=1
        if b>args.cap+1e-6:
            counts['slotted']+=1
            continue
        saved=W/f'{label}_dual.npy'
        num,ready,trunc=enumerate_routes(m,np.load(saved) if saved.exists() else warm,3,args.cap,4000)
        print('menu',label,num,SCALE,len(m.columns),trunc,flush=True)
        if ready and solve(m,args.cap,6,label,focus=(29,30),minimize_copies=True):
            (W/f'{label}_arithmetic.ir').write_text(ir)
            counts['ties or gains']+=1
            if args.cap<665 or counts['ties or gains']>=4:
                break
    print('conclusion',dict(counts),round(time.monotonic()-start,3),flush=True)


if __name__=='__main__':
    main()

"""Price replica routes when an incoming product crosses the outgoing sum."""
import argparse
from collections import Counter
from itertools import combinations, product
import os
import random
import time

import numpy as np

from boundary import FreePrices
from budget_master import enumerate_routes, solve
from handoff import lp_prices, read_overlap
from search_scipy import A, W, Model, N, T, dyadic_bound, ea
from semantic_scout import Trace


def guides():
    current = Trace(W/'control.ir')
    old = next(A.glob('attempt_0255*/work/pairs_000_seed.ir'))
    for trace, file in [
        (current, next(A.glob('attempt_0060*/work/all_masks_certificate.npz'))),
        (Trace(old), next(A.glob('attempt_0255*/work/free_gap_calibrated.npz'))),
    ]:
        data = np.load(file)
        raw = data['prices'].reshape(226, -1)
        yield FreePrices(trace.order, np.pad(raw, ((0, 0), (0, 8-raw.shape[1]))),
                         int(data['scale']))


def seams(trace, start, end, early, later_product):
    order = trace.order
    for b in range(start, end):
        incoming = order[b]
        if incoming[2] not in (1,2,4,8):
            continue
        value = next(s for s in trace.ops[incoming][1] if s[0]=='B')
        if any(value in trace.ops[k][1] for k in order[:b]):
            continue
        tail = order[max(0,b-6):b]
        outgoing = next((k for k in reversed(tail) if k[1]%4 != incoming[1]%4
                         and k[2] not in (1,2,4,8)), None)
        if outgoing is None:
            if not early or b == 0:
                continue
            outgoing = order[b-1]
        yield outgoing, incoming, value
        if later_product:
            for k in order[b+1:]:
                if value in trace.ops[k][1]:
                    yield outgoing, k, value


def local(trace, seam, width, tight):
    """Move either endpoint or both, preserving intervening arithmetic order."""
    outgoing, incoming, value = seam
    order = trace.order
    x, y = order.index(outgoing), order.index(incoming)
    remaining = [k for k in order if k not in (outgoing, incoming)]
    if tight:
        low, high = x+1, min(len(order),x+width+2)
        left_end = min(y,x+1)
    else:
        low, high = x+1, min(len(order),y+width+1)
        left_end = y
    for i,j in product(range(max(0,x-width), left_end),range(low,high)):
        moved = list(remaining)
        moved.insert(i, incoming)
        moved.insert(j, outgoing)
        if trace.legal(moved, trace.ops):
            yield moved, ((outgoing,incoming,value),)


def combine(trace, left, right):
    displaced = [k for order,seam in (left,right) for k in seam[0][:2]]
    if len(set(displaced))!=4:
        return None
    result = [k for k in trace.order if k not in displaced]
    for order,seam in (left,right):
        for k in (v for v in order if v in seam[0][:2]):
            idx = order.index(k)
            nxt = next((v for v in order[idx+1:] if v in result),None)
            pos = result.index(nxt) if nxt is not None else len(result)
            result.insert(pos,k)
    if trace.legal(result,trace.ops):
        return result, left[1]+right[1]
    return None


def schedule_cases(trace, rng, mode, coupled, later_product):
    splits = list(seams(trace, 0 if mode!='late' else 64,
                        64 if mode=='early' else 112, mode=='early',later_product))
    menu = [list(local(trace, s, 4 if mode=='late' else 3,later_product)) for s in splits]
    singles = [entry for group in menu for entry in group]
    rng.shuffle(singles)
    if not coupled:
        yield from singles
    pairs = list(combinations(range(len(menu)),2))
    for _ in range(750):
        if not pairs:
            break
        a,b = rng.choice(pairs)
        if not (menu[a] and menu[b]):
            continue
        combined = combine(trace, rng.choice(menu[a]), rng.choice(menu[b]))
        if combined:
            yield combined


def model_for(trace, order, crossings, slots, extra_all):
    ir = trace.emit(order, trace.ops)
    if ir is None:
        return
    path = W/f'cross_current_{os.getpid()}.ir'
    path.write_text(ir)
    crossing_indices = [order.index(k) for info in crossings for k in info[:2]]
    extras = Counter({i:1 + int(extra_all or any(abs(i-p)<=1 for p in crossing_indices))*slots
                      for i in range(len(order)+1)})
    return Model(path, extras)


def attempt(trace, order, crossings, transport, cap, limit, tag, slots, fork, width, extra_all):
    model = model_for(trace,order,crossings,slots,extra_all)
    if model is None:
        return 'peak',None
    warm = max((g.warm(model,order) for g in transport),
               key=lambda p:dyadic_bound(model,p,width)[0])
    prices,bound,it,stage = lp_prices(model,warm,width,cap,limit)
    print('price',tag,round(bound,6),it,stage,flush=True)
    if bound>cap:
        return 'excluded',None
    num,ready,truncated = enumerate_routes(model,prices,width,cap,1600)
    print('menu',tag,len(model.columns),truncated,ready,flush=True)
    if not ready:
        return 'empty',None
    roots = {r for r,k in trace.keys.items() if k in {v for _,_,v in crossings}}
    def allowed(root, route):
        return not fork or root not in roots or read_overlap(model,root,route)
    result = solve(model,cap,2,tag,admissible=allowed,diversify=True)
    if result is not None:
        (W/f'{tag}_arithmetic.ir').write_text(trace.emit(order,trace.ops))
        print('crossings',tag,crossings,flush=True)
        return 'witness',result
    return 'unresolved_truncated' if truncated else 'no_witness',None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode',choices=['early','late','all'])
    ap.add_argument('--seconds',type=float,default=80)
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--iterations',type=int,default=38)
    ap.add_argument('--slots',type=int,default=1)
    ap.add_argument('--seeds',type=int,default=1)
    ap.add_argument('--only',type=int)
    ap.add_argument('--fork',action='store_true')
    ap.add_argument('--coupled',action='store_true')
    ap.add_argument('--later-product',action='store_true')
    ap.add_argument('--extra-all',action='store_true')
    ap.add_argument('--width',type=int,default=3)
    ap.add_argument('--label',default='')
    ap.add_argument('--batch',type=int,default=35)
    opts = ap.parse_args()
    rng = random.Random(442)
    transport = list(guides())
    paths = [W/'control.ir']
    for i in (381,393,406,419,431):
        paths.append(next(A.glob(f'attempt_{i:04d}_ub_paired_routes*/candidate/best_4x4.ir')))
    start = time.monotonic()
    counts = Counter()
    seen = set()
    for n,path in enumerate(paths[:opts.seeds]):
        trace = Trace(path)
        queue = []
        for order,crossings in schedule_cases(trace,rng,opts.mode,opts.coupled,opts.later_product):
            if time.monotonic()-start>=opts.seconds:
                break
            key = tuple((k,trace.ops[k]) for k in order)
            if key in seen:
                continue
            seen.add(key)
            counts['orders']+=1
            bound = max(g.bound(order,trace.ops,trace) for g in transport)
            if bound>opts.cap:
                counts['free_excluded']+=1
                continue
            queue.append((abs(bound-opts.cap),counts['orders'],bound,order,crossings))
            if len(queue)>=opts.batch:
                break
        print('screen',n,dict(counts),len(queue),flush=True)
        for _,idx,bound,order,crossings in sorted(queue):
            if time.monotonic()-start>=opts.seconds:
                break
            if opts.only is not None and idx!=opts.only:
                continue
            label=f'{opts.label}{opts.mode}_{opts.cap}_{n}_{idx:04d}'
            counts['priced']+=1
            code,result=attempt(trace,order,crossings,transport,opts.cap,opts.iterations,
                                label,opts.slots,opts.fork,opts.width,opts.extra_all)
            counts[code]+=1
            if result is not None:
                print('summary',dict(counts),round(time.monotonic()-start,3),flush=True)
                return
    print('summary',dict(counts),round(time.monotonic()-start,3),flush=True)


if __name__=='__main__':
    main()

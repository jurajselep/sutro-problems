"""Price joint route columns with per-value constraints at panel handoff cuts."""
import argparse
from collections import Counter
from dataclasses import dataclass
import itertools
from pathlib import Path
import random
import time

import numpy as np
from scipy.optimize._highspy._core import _Highs, HighsModelStatus, HighsStatus

from boundary import FreePrices
from integral import select
from budget_master import enumerate_routes, solve
from search_scipy import A, Model, N, T, W, dyadic_bound
from semantic_scout import Trace, gaps


@dataclass(frozen=True)
class Handoff:
    donor: tuple
    reduction: tuple
    captured: tuple


def demands(model, trace, order, handoffs, mode):
    roots = {key: i for i, key in trace.keys.items()}
    cuts = {key: k for key, k in zip(order, np.flatnonzero(1-model.slots))}
    roots.update({key: N-len(order)+i for i, key in enumerate(order)})
    after = {p: ks for (p, _), ks in gaps(model, order).items()}
    for donor, reduction, captured in ((h.donor, h.reduction, h.captured) for h in handoffs):
        src, dest = roots[donor], roots[captured]
        read = cuts[reduction]
        pre, *later = after[reduction]
        copy = {'first':pre,'second':pre+1,'last':later[-1]-1}[mode]
        assert model.last[src] == read and model.slots[copy]
        assert model.reads[dest,later[-1]]
        model.need[src,read] |= 1
        model.ban[dest,copy] |= 1
        model.need[dest,copy+1:later[-1]+1] |= 1


def lp_prices(model, warm, width, cap, iterations):
    """Phase-I columns keep the restricted LP feasible under forced handoffs."""
    best_prices = warm
    exact, scale = dyadic_bound(model,warm,width)
    best = exact/scale
    if best > cap:
        return best_prices, best, 0, 'warm'
    solver = _Highs()
    for name, value in (('output_flag',False),('threads',1),('presolve','off'),('solver','simplex')):
        solver.setOptionValue(name,value)
    lo = np.r_[np.ones(N),np.full(len(model.cap),-np.inf)]
    hi = np.r_[np.ones(N),model.cap]
    assert solver.addRows(len(hi),lo,hi,0,[],[],[]) == HighsStatus.kOk
    assert solver.addCols(N,[2000]*N,[0]*N,[np.inf]*N,N,np.arange(N,dtype=np.int32),
                          np.arange(N,dtype=np.int32),np.ones(N)) == HighsStatus.kOk
    _, paths = model.price(warm,width)
    model.add_paths(paths)
    for r in range(N):
        for t in range(T):
            bit = 1<<t
            a, b = model.birth[r],model.last[r]+1
            if np.any(model.need[r,a:b]&~np.uint8(bit)) or np.any(model.ban[r,a:b]&bit):
                continue
            model.add(r,bytes([bit])*(b-a))
    loaded = 0
    for iteration in range(1,iterations+1):
        new = len(model.columns)-loaded
        begin = model.starts[loaded]
        offsets = np.asarray(model.starts[loaded:-1],dtype=np.int32)-begin
        indices = model.inds[begin:]
        assert solver.addCols(new,model.costs[loaded:],np.zeros(new),np.full(new,np.inf),
                              len(indices),offsets,indices,np.ones(len(indices))) == HighsStatus.kOk
        loaded += new
        assert solver.run() == HighsStatus.kOk and solver.getModelStatus() == HighsModelStatus.kOptimal
        marginal = np.asarray(solver.getSolution().row_dual)
        prices = np.maximum(0,-marginal[N:])
        minima, paths = model.price(prices,width)
        lower = float(minima.sum() - prices@model.cap)
        if lower > best - 1e-9:
            best, best_prices = lower,prices
        if best > cap+1e-6 or solver.getObjectiveValue()-lower < 1e-7:
            break
        for r in np.flatnonzero(minima < marginal[:N]-1e-7):
            model.add(r,paths[r,model.birth[r]:model.last[r]+1])
        if loaded == len(model.columns):
            break
    num,den = dyadic_bound(model,best_prices,width)
    return best_prices,num/den,iteration,'priced'


def shapes(trace, rng, family):
    """Preserve reader packets or move the k=2 donor producer with its consumer."""
    if family == 'interrupted':
        for _ in range(600):
            seed = rng.choice(trace)
            order = list(seed.order)
            panel_columns = [3, seed.order[75][1]%4, seed.order[89][1]%4]
            handoffs = []
            for (start,end),column in zip(((64,75),(75,89)),panel_columns):
                packets = [[k for k in seed.order[start:end] if k[1]==row*4+column]
                           for row in range(4)]
                rng.shuffle(packets)
                order[start:end] = [key for packet in packets for key in packet]
            for column,dest_column in zip(panel_columns,panel_columns[1:]):
                first = next(i for i,k in enumerate(order) if ('B',3,dest_column) in seed.ops[k][1])
                final = order[first-1]
                previous = order[first-2]
                if final[1]%4 != column or final[2] != 15 or previous[1] != final[1]:
                    break
                donors = [k for k in seed.ops[previous][1] if k[2]&4]
                if not donors or previous[2]==8:
                    break
                order.pop(first-1)
                order.insert(first+rng.randrange(2),final)
                handoffs.append(Handoff(donors[0],previous,('B',3,dest_column)))
            if len(handoffs)==2 and seed.legal(order,seed.ops):
                yield seed, order, seed.ops, tuple(handoffs), 'interrupted'
        return
    if family in ('boundary','mixed'):
        for seed in trace:
            panel_columns = [3, seed.order[75][1]%4, seed.order[89][1]%4]
            packet_lists = []
            for column in panel_columns[:-1]:
                packet_lists.append([
                    [key for key in seed.order if key[1]==row*4+column and key[2]&8]
                    for row in range(4)
                ])
            orders = list(itertools.product(
                itertools.permutations(range(4)),itertools.permutations(range(4))
            ))
            rng.shuffle(orders)
            spans = [(64,75),(75,89)]
            for choices in orders:
                order = list(seed.order)
                handoffs = []
                for panel, (packets, perm, (start,end), next_col) in enumerate(zip(
                        packet_lists,choices,spans,panel_columns[1:])):
                    packet_order = [key for idx in perm for key in packets[idx]]
                    assert len(packet_order) == end-start
                    order[start:end] = packet_order
                    reduction = packet_order[-1]
                    prior = seed.ops[reduction][1]
                    donor = next(k for k in prior if k[2]&4)
                    if family == 'mixed' and panel == (choices[1][0] % 2):
                        donor = next(k for k in prior if k[2]&8)
                    handoffs.append(Handoff(donor,reduction,('B',3,next_col)))
                assert seed.legal(order,seed.ops)
                yield seed, order, seed.ops, tuple(handoffs), family
        return
    for source_index in (range(2) if family in ('probe','sample') else ()):
        seed = trace[source_index]
        first_panel = seed.order[64:75]
        rows = (3,7,11,15)
        packets = {j:[k for k in first_panel if k[1] == j] for j in rows}
        for perm in itertools.permutations(rows):
            order = seed.order[:64] + [k for row in perm for k in packets[row]] + seed.order[75:]
            yield seed, order, seed.ops, (Handoff(('C',15,4),('C',15,7),('B',3,3)),), 'first_panel'
    for seed in trace:
        panel_columns = [seed.order[75][1]%4,seed.order[89][1]%4]
        for configuration in itertools.product((0,1,2),repeat=2):
            if not any(configuration):
                continue
            order = list(seed.order)
            handoffs = []
            for column, option in zip(panel_columns,configuration):
                if not option:
                    continue
                row = 12+column
                donor, pred, dest = ('C',row,4),('C',row,7),('B',3,column)
                moving = (pred,) if option == 1 else (donor,pred)
                for k in moving:
                    order.remove(k)
                at = next(i for i,k in enumerate(order) if dest in seed.ops[k][1])
                order[at:at] = moving
                handoffs.append(Handoff(donor,pred,dest))
            if seed.legal(order,seed.ops):
                yield seed, order, seed.ops, tuple(handoffs), 'late_panel'
    if family in ('probe','late'):
        return
    for _ in range(1800):
        seed = rng.choice(trace)
        order = list(seed.order)
        ops = seed.ops
        panel_columns = [seed.order[75][1]%4,seed.order[89][1]%4]
        scope = rng.choice([panel_columns, panel_columns[:1],panel_columns[1:],[3], [3,*panel_columns]])
        handoffs = []
        for column in scope:
            row = 12+column
            donor, pred, dest = ('C',row,4),('C',row,7),('B',3,column)
            # Reorder whole product/consumer packets independently in each panel.
            packets = [[k for k in order if k[1]==r*4+column and k[2]&8] for r in range(4)]
            at = min(order.index(k) for packet in packets for k in packet)
            if rng.random() < .7:
                for packet in packets:
                    for k in packet:
                        order.remove(k)
                rng.shuffle(packets)
                order[at:at] = [k for packet in packets for k in packet]
            moving = [pred] if rng.random() < .65 else [donor,pred]
            for key in moving:
                order.remove(key)
            at = next(i for i,k in enumerate(order) if dest in ops[k][1])
            order[at:at] = moving
            picked = donor if rng.random()<.8 else ('C',row,3)
            handoffs.append(Handoff(picked,pred,dest))
        if seed.legal(order,ops):
            yield seed, order, ops, tuple(handoffs), 'sample'


def read_overlap(model, root, route):
    """Two replicas coexist, then each serves an arithmetic read."""
    serving = [0] * len(route)
    used = 0
    start = model.birth[root]
    for i in range(len(route)-1,-1,-1):
        current = route[i]
        used &= current
        if model.reads[root,start+i]:
            used |= current & -current
        serving[i] = used
    return any(mask.bit_count()>=2 for mask in serving)


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('family',choices=['probe','late','sample','boundary','interrupted','mixed'])
    cli.add_argument('--seconds',type=int,default=100)
    cli.add_argument('--cap',type=int,default=665)
    cli.add_argument('--iterations',type=int,default=35)
    cli.add_argument('--slots',type=int,default=2)
    cli.add_argument('--local-slots',action='store_true')
    cli.add_argument('--copy-mode',choices=['first','second','last','both'],default='both')
    cli.add_argument('--min-handoffs',type=int,default=1)
    cli.add_argument('--any-route',action='store_true')
    cli.add_argument('--highs',action='store_true')
    cli.add_argument('--only-case',type=int,default=0)
    cli.add_argument('--solve-seconds',type=float,default=3)
    args = cli.parse_args()
    sources = [W/'control.ir',next(A.glob('attempt_0255*/work/pairs_000_seed.ir'))]
    trace = [Trace(p) for p in sources]
    old = [np.load(next(A.glob('attempt_0060*/work/all_masks_certificate.npz'))),
           np.load(next(A.glob('attempt_0255*/work/free_gap_calibrated.npz')))]
    guides = []
    for t,p in zip(trace,old):
        raw = p['prices'].reshape(226,-1)
        guides.append(FreePrices(t.order,np.pad(raw,((0,0),(0,8-raw.shape[1]))),int(p['scale'])))
    seen, counts = set(), Counter()
    start = time.monotonic()
    for trace, order, ops, handoffs, family in shapes(trace,random.Random(381),args.family):
        if len(handoffs) < args.min_handoffs:
            continue
        key = (tuple(order),handoffs)
        if key in seen:
            continue
        seen.add(key)
        if args.only_case and len(seen) != args.only_case:
            continue
        counts['orders'] += 1
        free = max(g.bound(order,ops,trace) for g in guides)
        if free > args.cap:
            counts['free'] += 1
            continue
        path = W/f'{args.family}_{args.cap}_{args.min_handoffs}_current.ir'
        ir = trace.emit(order,ops)
        assert ir is not None
        path.write_text(ir)
        extra = Counter({i:args.slots for i in range(113)})
        if args.local_slots:
            extra = Counter({i:(args.slots if 60<=i<=104 else 1) for i in range(113)})
        modes = ('first','last') if args.copy_mode == 'both' else (args.copy_mode,)
        for mode in (modes if args.slots>1 else ('first',)):
            if time.monotonic()-start >= args.seconds:
                break
            model = Model(path,extra)
            demands(model,trace,order,handoffs,mode)
            warm = max((g.warm(model,order) for g in guides),key=lambda p:dyadic_bound(model,p,3)[0])
            prices, bound, iterations, stage = lp_prices(model,warm,3,args.cap,args.iterations)
            label = f'{args.family}_{args.cap}_{args.min_handoffs}_{len(seen):04}_{mode}'
            print('trial',label,family,bound,iterations,stage,handoffs,flush=True)
            counts[stage] += 1
            if bound > args.cap:
                counts['excluded'] += 1
                continue
            num,ready,truncated = enumerate_routes(model,prices,3,args.cap,2400)
            print('menu',label,num,len(model.columns),truncated,flush=True)
            if ready:
                counts['integral'] += 1
                # Enforce a useful overlapping B route at each requested handoff.
                roots = tuple(next(r for r,k in trace.keys.items() if k==h.captured) for h in handoffs)
                def accepts(root, route):
                    return args.any_route or root not in roots or read_overlap(model,root,route)
                if args.highs:
                    result = select(model,args.cap,label,accepts,seconds=args.solve_seconds)
                else:
                    result = solve(model,args.cap,args.solve_seconds,label,admissible=accepts)
                if result:
                    counts['witness'] += 1
                    (W/f'{label}_arithmetic.ir').write_text(ir)
                    if args.cap < 665:
                        break
        if (args.cap < 665 and counts['witness']) or time.monotonic()-start >= args.seconds:
            break
    print('summary',dict(counts),round(time.monotonic()-start,3),flush=True)


if __name__ == '__main__':
    main()

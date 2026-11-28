"""Price a shared-A bridge with a direct tier-one ownership transfer."""
import argparse
from collections import Counter
from itertools import permutations
import random
import time

import numpy as np

from budget_master import enumerate_routes, solve
from crossings import guides
from handoff import lp_prices, read_overlap
from integral import select
from search_scipy import A, N, W, Model, dyadic_bound
from semantic_scout import Trace


def variants(trace, radius, kind):
    order = trace.order
    products = [k for k in order if trace.ops[k][0] == 'mul']
    pos = {k: i for i,k in enumerate(order)}
    for p,q in permutations(products, 2):
        a,b = trace.ops[p][1], trace.ops[q][1]
        shared = next((s for s in a if s[0]=='A' and s in b), None)
        if shared is None or abs(pos[p]-pos[q]) > radius:
            continue
        outgoing = p if kind == 'partial-first' else q
        incoming = q if kind == 'partial-first' else p
        captured = next(s for s in trace.ops[incoming][1] if s[0]=='B')
        reduction, = trace.successors[outgoing]
        packet = (p,reduction,q) if kind == 'partial-first' else (p,q,reduction)
        base = [k for k in order if k not in packet]
        anchors = [sum(pos[k]<pos[m] for k in base) for m in packet]
        places = sorted(set(j for i in anchors for j in range(max(i-2,0),min(i+3,len(base)+1))))
        for i in places:
            trial = base[:i]+list(packet)+base[i:]
            if trace.legal(trial,trace.ops):
                yield trial, shared, captured, p, q, reduction


def constraints(model, trace, order, shared, captured, p, q, reduction, kind, fork, atier, donor_mode, slot_offset):
    roots = {k:r for r,k in trace.keys.items()}
    roots.update({k:32+i for i,k in enumerate(order)})
    events = dict(zip(order,np.flatnonzero(1-model.slots)))
    a,b = roots[shared],roots[captured]
    pp,qq,rr = map(events.get,(p,q,reduction))
    model.need[a,pp:qq+1] |= 1<<(atier-1)
    model.ban[a,pp:qq+1] |= (1<<(atier-1))-1
    outgoing = p if kind == 'partial-first' else q
    old, = (s for s in trace.ops[reduction][1] if s != outgoing)
    donor = roots[outgoing if donor_mode == 'product' else old]
    if kind == 'partial-first':
        model.need[donor,(pp+1 if donor_mode=='product' else rr):rr+1] |= 1
        capture = rr+1+slot_offset
        assert model.slots[capture]
        model.ban[b,capture] |= 1
        model.need[b,capture+1:qq+1] |= 1
        if fork:
            # Keeping the exact same backing tier through the copy guarantees a fork.
            model.need[b,capture:qq+1] |= 1<<(fork-1)
    else:
        model.need[b,pp] |= 1
        model.ban[b,pp+1:min(qq+2,model.last[b]+1)] |= 1
        if donor_mode == 'old':
            # Move an existing partial into the address vacated by the B capture.
            transfer = pp+1+slot_offset
            if model.birth[donor] > transfer or not model.slots[transfer]:
                return False
            model.ban[donor,transfer] |= 1
            model.need[donor,transfer+1:rr+1] |= 1
        else:
            model.need[donor,qq+1:rr+1] |= 1
        if fork:
            if model.last[b] <= pp:
                return False
            model.need[b,pp:pp+2] |= 1<<(fork-1)
    return True


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('kind',choices=['partial-first','capture-first'])
    cli.add_argument('--cap',type=int,default=664)
    cli.add_argument('--seconds',type=int,default=50)
    cli.add_argument('--radius',type=int,default=19)
    cli.add_argument('--iterations',type=int,default=30)
    cli.add_argument('--slots',type=int,default=2)
    cli.add_argument('--seeds',default='0')
    cli.add_argument('--fork',type=int,default=0)
    cli.add_argument('--donor',choices=('product','old'),default='product')
    cli.add_argument('--atier',type=int,default=2)
    cli.add_argument('--width',type=int,default=2)
    cli.add_argument('--limit',type=int,default=1600)
    cli.add_argument('--label',default='probe')
    cli.add_argument('--only',type=int,default=None)
    cli.add_argument('--solve-seconds',type=float,default=3)
    cli.add_argument('--first-slot',type=int,default=0)
    cli.add_argument('--trim',action='store_true')
    cli.add_argument('--highs',action='store_true')
    cli.add_argument('--use-backup',action='store_true')
    cli.add_argument('--late-peer',action='store_true')
    args = cli.parse_args()
    start=time.monotonic()
    transport=list(guides())
    rng=random.Random(506)
    seen=set()
    counts=Counter()
    scratch=W/f'{args.label}_arithmetic.ir'
    cases=[]
    for n in map(int,args.seeds.split(',')):
        source = W/'control.ir' if not n else next(A.glob(f'attempt_{n:04d}_ub_paired_routes*/candidate/best_4x4.ir'))
        trace=Trace(source)
        for order,*bridge in variants(trace,args.radius,args.kind):
            if args.late_peer and bridge[1] not in (('B',3,1),('B',3,2)):
                continue
            key=(tuple((k,trace.ops[k]) for k in order),tuple(bridge))
            if key in seen:
                continue
            seen.add(key)
            cases.append((trace,order,bridge,n))
    rng.shuffle(cases)
    for trace,order,bridge,n in cases:
        if time.monotonic()-start > args.seconds:
            break
        counts['processed']+=1
        ident=f'{args.label}_{counts["processed"]}'
        if args.only and counts['processed'] != args.only:
            continue
        free=max(g.bound(order,trace.ops,trace) for g in transport)
        if free>args.cap:
            counts['free_excluded']+=1
            continue
        ir=trace.emit(order,trace.ops)
        if ir is None:
            counts['peak']+=1
            continue
        scratch.write_text(ir)
        extra=Counter({i:args.slots for i in range(len(order)+1)})
        model=Model(scratch,extra)
        if not constraints(model,trace,order,*bridge,args.kind,args.fork,args.atier,args.donor,args.first_slot):
            counts['invalid_transfer']+=1
            continue
        backing = next(r for r,k in trace.keys.items() if k==bridge[1])
        if args.use_backup:
            reads = np.flatnonzero(model.reads[backing])
            arithmetic = np.flatnonzero(1-model.slots)
            bridged_read = arithmetic[order.index(bridge[3 if args.kind=='partial-first' else 2])]
            later = reads[reads>bridged_read]
            if not len(later):
                counts['no_later_read']+=1
                continue
            model.ban[backing,bridged_read+1:later[0]+1] |= 1
            if args.fork:
                model.need[backing,bridged_read+1:later[0]+1] |= 1<<(args.fork-1)
        warm=max((g.warm(model,order) for g in transport),key=lambda p:dyadic_bound(model,p,args.width)[0])
        prices,bound,it,stage=lp_prices(model,warm,args.width,args.cap,args.iterations)
        print('price',ident,n,bound,it,stage,bridge,flush=True)
        if bound>args.cap:
            counts['slotted_excluded']+=1
            continue
        _,ready,truncated=enumerate_routes(model,prices,args.width,args.cap,args.limit,trim=args.trim,
            untrimmed_roots=(backing,) if args.fork else ())
        counts['menu']+=1
        counts['truncated']+=bool(truncated)
        print('menu',ident,len(model.columns),truncated,ready,flush=True)
        (W/f'{ident}_order.ir').write_text(ir)
        np.save(W/f'{ident}_prices.npy',prices)
        (W/f'{ident}_case.txt').write_text(repr((args, n, bridge))+'\n')
        if ready:
            def admissible(r,path):
                return not args.use_backup or r != backing or read_overlap(model,r,path)
            if args.highs:
                score=select(model,args.cap,ident,admissible,seconds=args.solve_seconds)
            else:
                score=solve(model,args.cap,args.solve_seconds,ident,diversify=False,admissible=admissible)
            if score is not None:
                counts['witness']+=1
                break
    print('summary',args.label,'total',len(cases),dict(counts),'seconds',round(time.monotonic()-start,3),flush=True)


if __name__=='__main__':
    main()

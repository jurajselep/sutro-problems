"""Joint integer-dual screening of separated relay and neighboring capture slots."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import time

from probe import ea, rebuild, input_routes
from price import Screen, SCALE
import numpy as np

HERE = Path(__file__).resolve().parent

def priced_routes(screen, root, n_hops, mode, radius):
    reads = np.array([i for i,_ in screen.uses[root]],dtype=np.int64)
    prices = np.stack(screen.prefixes, axis=1)
    for part in product(range(n_hops+1),repeat=len(reads)):
        if n_hops and n_hops not in part:
            continue
        if mode=='all-served' and n_hops==2 and len(set(part))!=3:
            continue
        if mode=='relay-served' and n_hops==2 and 1 not in part:
            continue
        if n_hops==2 and part[-1]!=2:
            continue
        subs = [reads[np.equal(part,k)] for k in range(n_hops+1)]
        def slots(k):
            last = int(min(reads[np.greater_equal(part,k)]))
            lo = max(0,last-radius)
            return np.array(sorted(set(range(lo,last+1)) |
                                   {i for i in screen.copies[root] if i<=last}))
        if n_hops==2:
            first,last = np.meshgrid(slots(1),slots(2),indexing='ij')
            ok = first<last if mode=='all-served' else first<=last
            gaps = np.stack([first[ok],last[ok]],axis=1)
        elif n_hops==1:
            gaps = slots(1)[:,None]
        else:
            gaps = np.zeros((1,0),dtype=np.int64)
        cost = np.zeros((len(gaps),len(screen.offsets)),dtype=np.int64)
        for k, assigned in enumerate(subs):
            b = gaps[:,k-1] if k else 0
            e = int(max(assigned))+1 if len(assigned) else 0
            read_count = len(assigned)
            if k<n_hops:
                e = np.maximum(e,gaps[:,k])
                read_count += 1
            cost += (prices[e]-prices[b]+read_count*SCALE*screen.tier).min(axis=-1)
        cost -= np.stack(screen.fixed)[:,root]
        yield part, gaps, cost

def collect(menu):
    groups = list(menu)
    width = groups[0][1].shape[1]
    info = np.concatenate([np.column_stack([np.full(len(gaps),width),gaps,
                            np.tile(part,(len(gaps),1))]) for part,gaps,_ in groups])
    costs = np.concatenate([cost for _,_,cost in groups])
    return info,costs

def canonical(program, src, dst):
    ops = list(program.ops)
    ops.insert(dst,ops.pop(src))
    available = set(range(32))
    for op in ops:
        if not set(op.srcs)<=available:
            return None
        available.add(op.dest)
    return ea.canonicalize_ssa(ea.SSAProgram(ops,program.outputs))

def screen_pairs(screen, roots, mode, radius, other_max, cap):
    groups = [collect(priced_routes(screen,roots[0],2,mode,radius))]
    for hops in range(other_max+1):
        groups.append(collect(priced_routes(screen,roots[1],hops,'transport',radius)))
    count = 0
    survivors = []
    # For each price vector the two route premiums add. Use individual
    # minima as a necessary condition, then test the exact joint lower bound.
    for other,other_cost in groups[1:]:
        first,first_cost = groups[0]
        count += len(first)*len(other)
        offsets = np.array(screen.offsets)
        a = (first_cost + other_cost.min(axis=0) + offsets <= cap*SCALE).all(axis=1)
        b = (other_cost + first_cost.min(axis=0) + offsets <= cap*SCALE).all(axis=1)
        first,first_cost = first[a],first_cost[a]
        other,other_cost = other[b],other_cost[b]
        print('screen-size',len(first),len(other),'offsets',offsets/SCALE,flush=True)
        for route,c in zip(other,other_cost):
            lower = (first_cost + c + offsets).max(axis=1)
            ok = np.flatnonzero(lower<=cap*SCALE)
            for j in ok:
                survivors.append((int(lower[j]),tuple(first[j]),tuple(route)))
    return count,survivors

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--roots', nargs=2, type=int, default=(30,31))
    ap.add_argument('--ir',type=Path,default=HERE/'control.ir')
    ap.add_argument('--move', nargs=2,type=int)
    ap.add_argument('--limit', type=int, default=800)
    ap.add_argument('--radius', type=int, default=200)
    ap.add_argument('--cap', type=int, default=665)
    ap.add_argument('--mode', choices=('all-served','relay-served','transport'),default='relay-served')
    ap.add_argument('--other-max', type=int, choices=(1,2),default=1)
    ap.add_argument('--label', default='paired')
    args = ap.parse_args()
    started = time.monotonic()
    program,_ = ea.parse_ir_to_ssa(args.ir.read_text())
    if args.move:
        program = canonical(program,*args.move)
        assert program is not None
    screen = Screen(program,8)
    roots = tuple(args.roots)
    count,survivors = screen_pairs(screen,roots,args.mode,args.radius,args.other_max,args.cap)
    print('pairs',count,'survivors',len(survivors),'seconds',round(time.monotonic()-started,2),flush=True)
    rng = np.random.default_rng(213)
    rng.shuffle(survivors)
    survivors.sort(key=lambda r:(r[0],-len(set(r[1][-4:])), -int(r[1][2]>r[1][1])))
    seen = set()
    counts = Counter()
    rank = ()
    best = args.cap
    for bound,*pair in survivors:
        if bound>best*SCALE or len(seen)>=args.limit:
            break
        edits = {r:(tuple(vector[1:1+vector[0]]),tuple(vector[-4:]))
                 for r,vector in zip(roots,pair)}
        for ordering in (edits,dict(reversed(list(edits.items())))):
            trace = rebuild(program,ordering)
            key = tuple(trace.ops)
            if key in seen:
                continue
            seen.add(key)
            addr,cost,exact=ea.solve_tier_exact(trace,cutoff=best+1,max_tier=8,time_limit=1.25)
            if addr is None:
                counts['unresolved' if cost>=10**9 else 'cutoff']+=1
                continue
            assert cost*SCALE>=bound
            counts[cost,exact]+=1
            _,copies,_=input_routes(trace)
            r = roots[0]
            addresses=[addr[r]]+[addr[trace.ops[i].dest] for i in copies[r]]
            tiers=list(map(ea.addr_cost,addresses))
            part=edits[r][1]
            new_rank=(len(set(tiers)),len(set(part)),copies[r][1]-copies[r][0]>1,
                      len(copies[roots[1]])!=len(screen.copies[roots[1]]))
            if not rank or cost<best or cost==best and new_rank>rank:
                ir=ea.emit_ir_from_ssa(trace,addr)
                assert ea.verify_and_score_ir(ir)==cost
                print('witness',cost,exact,edits,addresses,'bound',bound/SCALE,flush=True)
                (HERE/(args.label+'.ir')).write_text(ir)
                rank,best=new_rank,cost
    print('summary',best if rank else 'no-witness',len(seen),dict(counts),
          round(time.monotonic()-started,2),flush=True)

if __name__=='__main__':
    main()

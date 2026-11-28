"""Reorder late product and reduction chains around an overlapping donor."""
import argparse
from collections import Counter
from itertools import permutations
from pathlib import Path
import random
import time

from exchange import WORK, allocate, candidate, ea, make_case


def interleave(window, sources, rng):
    rows = set(window)
    remaining = set(window)
    order = []
    preferred = dict(zip(window, range(len(window))))
    jitter = {v: preferred[v] + rng.gauss(0,rng.choice((1,2,4,7))) for v in window}
    while remaining:
        selected = min((v for v in remaining if not sources[v] & remaining),key=jitter.get)
        order.append(selected)
        remaining.remove(selected)
    return tuple(order)


def group_chains(window, nodes, readers):
    ancestry = {}
    for v in window:
        starts = {v} if v in readers else set()
        ancestry[v] = starts.union(*(ancestry.get(s,set()) for s in nodes[v].srcs))
    groups = {v: [] for v in sorted(readers)}
    for v in window:
        if len(ancestry[v]) != 1:
            return
        groups[next(iter(ancestry[v]))].append(v)
    bundles = list(groups.values())
    for order in permutations(bundles):
        yield tuple(v for chain in order for v in chain)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('paths',nargs='+',type=Path)
    parser.add_argument('--seconds',type=int,default=125)
    parser.add_argument('--seed',type=int,default=355)
    parser.add_argument('--cutoff',type=int,default=668)
    parser.add_argument('--label',default='tail')
    parser.add_argument('--capture',action='store_true')
    args=parser.parse_args()
    stop=time.monotonic()+args.seconds
    rng=random.Random(args.seed)
    best=(args.cutoff,0)
    stats=Counter()
    seen=set()
    cases=[]
    for path in args.paths:
        for case in make_case(path):
            a,b,root,readers,nodes,cuts,span,outs,loc=case
            if root not in range(28,32):
                continue
            orig=tuple(nodes)
            start=min(orig.index(v) for v in readers)
            end=max(orig.index(v) for v in readers)+1
            while end<len(orig) and nodes[orig[end]].code=='add':
                end+=1
            sources={v:set(op.srcs) for v,op in nodes.items()}
            cases.append((path,case,orig,start,end,sources))
    def price(path,case,order):
        nonlocal best
        stats['unique orders']+=1
        for p,eligible,raw,shrink,cuts in candidate(case,order,args.capture):
            if time.monotonic()>stop:
                break
            key=tuple(p.ops),eligible
            if key in seen:
                continue
            seen.add(key)
            loc,score,exact=allocate(p,cutoff=best[0]+1,eligible=eligible,time_limit=.35)
            stats['cost bound or failed' if loc is None else score]+=1
            if loc is None or (score,-shrink)>=best:
                continue
            best=score,-shrink
            ir=ea.emit_ir_from_ssa(p,loc)
            assert ea.verify_and_score_ir(ir)==score
            hits=[(raw[i-32].dest, raw[i-32].code, raw[i-32].srcs) for i in eligible if loc[i]==1]
            ids={op.dest:i for i,op in enumerate(raw,32)}
            _,born,ends,*_=ea.extract_liveness_and_cliques(p)
            merge=ids[case[0]]
            detail=dict(seed=str(path),replicas=case[:3], readers=sorted(case[3]), span=case[6],
                        shrink=shrink,cuts=cuts,hits=hits,merged=(loc[merge],born[merge],ends[merge]),
                        exact=exact,score=score, order=order)
            print(detail,flush=True)
            (WORK/f'{args.label}.ir').write_text(ir)
            (WORK/f'{args.label}.txt').write_text(repr(detail)+'\n')
    seen_orders=set()
    for path,case,orig,start,end,sources in cases:
        for middle in group_chains(orig[start:end],case[4],case[3]):
            order=orig[:start]+middle+orig[end:]
            seen_orders.add((path,case[0],order))
            price(path,case,order)
    for trial in range(100000):
        if time.monotonic()>stop or not cases:
            break
        path,case,orig,start,end,sources=cases[trial%len(cases)]
        start=max(0,start-rng.randrange(0,7))
        end=min(len(orig),end+rng.randrange(0,5))
        middle=interleave(orig[start:end],sources,rng)
        order=orig[:start]+middle+orig[end:]
        key=path,case[0],order
        if key in seen_orders:
            continue
        seen_orders.add(key)
        price(path,case,order)
    print('finish',dict(stats),flush=True)


if __name__=='__main__':
    main()

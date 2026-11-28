"""Join independently generated merge routes, then replay capacity prices on the joint order."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import random

import numpy as np

from beam import Panel, ea, span
from screen import prices_for, lifetimes, SCALE

WORK = Path(__file__).resolve().parent


def routes(panel, c, band):
    refs = tuple(g for g,(d,_,_) in zip(panel.slots,panel.original) if c==d)
    orig = tuple((a,b) for d,a,b in panel.original if c==d)
    leaves = sorted((g+1,m) for g,(d,m,_) in panel.leaves.items() if c==d)

    def enumerate_routes(stage, after, masks, cursor, route):
        if stage==3:
            yield route
            return
        gap = refs[stage]
        for g in range(max(0,after,gap-band),min(len(panel.fixed),gap+band)+1):
            while cursor<len(leaves) and leaves[cursor][0]<=g:
                masks = masks + (leaves[cursor][1],)
                cursor += 1
            for a,b in combinations(sorted(masks),2):
                rest = tuple(m for m in masks if m not in (a,b))
                yield from enumerate_routes(stage+1,g,(*rest,a|b),cursor,
                                            (*route,(g,c,a,b)))
    counts = defaultdict(list)
    for route in enumerate_routes(0,0,(),0,()):
        key = tuple((a,b) for _,_,a,b in route)
        g = tuple(g for g,_,_,_ in route)
        counts[key].append((g,route))
    return orig,refs,counts


def shuffles(a,b):
    if not a or not b:
        yield a+b
    elif a[0][0]<b[0][0]:
        for tail in shuffles(a[1:],b):
            yield (a[0],)+tail
    elif b[0][0]<a[0][0]:
        for tail in shuffles(a,b[1:]):
            yield (b[0],)+tail
    else:
        for tail in shuffles(a[1:],b):
            yield (a[0],)+tail
        for tail in shuffles(a,b[1:]):
            yield (b[0],)+tail


def run(args):
    rng = random.Random(args.seed)
    anchors = [ea.parse_ir_to_ssa((WORK/p).read_text())[0] for p in args.anchors]
    prices = [prices_for(pg) for pg in anchors]
    seen = set()
    profiles = set()
    stats = Counter()
    best = (9999,99999)
    panels = list(combinations(range(16),2))
    rng.shuffle(panels)
    if args.pairs:
        panels = [tuple(map(int,p.split(','))) for p in args.pairs]
    for index,pair in enumerate(panels[:args.panels]):
        anchor = anchors[index % len(anchors)]
        panel = Panel(anchor,pair)
        left,right = [routes(panel,c,args.band) for c in pair]
        background = []
        b,d,_ = lifetimes(anchor)
        selected = set(v for _,_,v in panel.leaves.values()) | {
            op.dest for op in anchor.ops if op not in panel.fixed
        }
        for g in (0, *(op.dest-31 for op in panel.fixed)):
            background.append(sum(int(i not in selected and b[i]<=g<d[i])
                                  for i in range(len(b))))
        arrivals = np.zeros(len(panel.fixed)+1,dtype=np.int64)
        for g in panel.leaves:
            arrivals[g+1] += 1
        arrivals = np.cumsum(arrivals)
        weights = 1+4*(np.asarray(background)+arrivals>=36)
        # Score each gap tuple once even when several topologies share it.
        geometry = {}
        for _,refs,families in (left,right):
            for variants in families.values():
                for g,_ in variants:
                    geometry[g,refs] = (sum(g) + args.drift*sum(abs(a-b) for a,b in zip(g,refs)),
                                        np.searchsorted(g,np.arange(len(arrivals)),side='right'))
        ranked = []
        for (o1,r1,f1),(o2,r2,f2) in [(left,right)]:
            for (t1,v1),(t2,v2) in product(f1.items(),f2.items()):
                if (t1!=o1)+(t2!=o2)<args.changes:
                    continue
                if args.balance and not any(a.bit_count()==b.bit_count()==2
                                            for a,b in (*t1,*t2)):
                    continue
                choices = []
                for (g1,p1),(g2,p2) in product(v1,v2):
                    s1,u1 = geometry[g1,r1]
                    s2,u2 = geometry[g2,r2]
                    # More costly to retain an extra sum at a crowded cut.
                    live = arrivals-u1-u2
                    overflow = np.maximum(0,live+background-35)
                    cost = s1+s2 + args.peak*float(weights @ (overflow*overflow))
                    choices.append((cost,rng.random(),p1,p2))
                ranked.extend(sorted(choices)[:args.per_tree])
        for _,_,p1,p2 in sorted(ranked):
            for route in shuffles(p1,p2):
                slots, path = zip(*[(g,(c,a,b)) for g,c,a,b in route])
                pg = panel.build(slots,path)
                key = tuple((op.code,tuple(sorted(op.srcs)) if op.code=='add' else op.srcs)
                            for op in pg.ops)
                if key in seen:
                    continue
                seen.add(key)
                life = lifetimes(pg)
                profile = tuple(sorted(zip(*(row.tolist() for row in life))))
                if profile in profiles:
                    stats['same weighted intervals'] += 1
                    continue
                profiles.add(profile)
                lb = max(pricer.bound_prepared(pg,life) for pricer in prices)
                if lb > args.cap*SCALE:
                    stats['dual', (lb+SCALE-1)//SCALE] += 1
                    continue
                cost_limit = args.cap+1
                placement, cost, exact = ea.solve_tier_exact(pg,max_tier=8,
                    cutoff=cost_limit,time_limit=.38)
                stats['placed' if placement else 'cutoff',cost,exact] += 1
                if placement and (cost,span(pg)) < best:
                    ir = ea.emit_ir_from_ssa(pg,placement)
                    assert ea.verify_and_score_ir(ir)==cost
                    best = cost,span(pg)
                    (WORK/args.output).write_text(ir)
                    print('best',index,pair,best,'route',route,flush=True)
        if args.pairs or index%10==9:
            print('progress',index+1,'seen',len(seen),'stats',dict(stats),flush=True)
    print('final',len(seen),dict(stats),flush=True)


if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--band',type=int,default=1)
    p.add_argument('--pairs',nargs='+')
    p.add_argument('--panels',type=int,default=120)
    p.add_argument('--per-tree',type=int,default=4)
    p.add_argument('--drift',type=float,default=.4)
    p.add_argument('--peak',type=float,default=1)
    p.add_argument('--changes',type=int,default=1)
    p.add_argument('--balance',action='store_true')
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--seed',type=int,default=454)
    p.add_argument('--anchors',nargs='+',default=['control.ir'])
    p.add_argument('--output',default='pair-grid.ir')
    run(p.parse_args())

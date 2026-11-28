"""Enumerate stable interleavings of separator regions across their anchor cuts."""
import argparse
from collections import Counter
from itertools import combinations
import json
from math import comb
import random
import time

from separator import W, allocate, deps, identity, n, ops, sem, users


def interleavings(row, rng, max_width, samples, augment):
    p, q, cut = (row[key] for key in ('partial', 'consumer', 'cut'))
    core = set(row['region'])
    early = row['direction'] == 'advance'
    regions = [core]
    if augment:
        # Group one neighboring gate that directly reads a value produced
        # or used by the region. The latter uses the separator as connector.
        produced = {ops[i].dest for i in core}
        read = {v for i in core for v in ops[i].srcs}
        for i in range(max(0,min(core)-3), min(n,max(core)+4)):
            if i not in core and i not in (p,q):
                if set(ops[i].srcs) & (produced | read) or ops[i].dest in read:
                    regions.append(core | {i})
    for region in regions:
        lo, hi = min(cut,min(region)), max(cut,max(region))+1
        length = hi-lo
        if length > max_width:
            continue
        gates = sorted(region)
        background = [i for i in range(lo,hi) if i not in region]
        if comb(length,len(gates)) <= samples:
            placements = combinations(range(lo,hi),len(gates))
        else:
            placements = {tuple(sorted(rng.sample(range(lo,hi),len(gates)))) for _ in range(samples)}
        for places in placements:
            if early and places[0] >= min(core) or not early and places[-1] <= max(core):
                continue
            locations = dict(zip(places,gates))
            follow = iter(background)
            weave = tuple(locations[i] if i in locations else next(follow) for i in range(lo,hi))
            where = {i: j for j,i in enumerate(weave,lo)}
            if any(where.get(d,d) >= where[i] for i in weave for d in deps[i]):
                continue
            new_span = where.get(q,q)-where.get(p,p)
            if new_span >= q-p:
                continue
            # Check which region values are exposed at the original cut.
            # Record separator at the original anchor as well as which edges
            # actually cross when the region's instructions are interleaved.
            in_cut = {ops[d].dest for i in region for d in deps[i] if d < cut and d not in region}
            in_cut.update(v for i in region for v in ops[i].srcs if v<32)
            out_cut = {ops[i].dest for i in region if i < cut and any(u>=cut for u in users[i])}
            boundary = sorted(in_cut if early else out_cut)
            if not boundary or len(boundary)>7:
                continue
            proposal = identity[:lo] + weave + identity[hi:]
            yield proposal, dict(partial=p,consumer=q,cut=cut,span=[q-p,new_span],
                                 direction=row['direction'],region=gates,boundary=boundary)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds', type=int, default=150)
    ap.add_argument('--prefix', default='weave')
    ap.add_argument('--augment', action='store_true')
    ap.add_argument('--max-width',type=int,default=28)
    ap.add_argument('--score',type=int,default=667)
    ap.add_argument('--samples',type=int,default=350)
    args = ap.parse_args()
    end = time.monotonic()+args.seconds
    rng = random.Random(121)
    rows = [json.loads(line) for line in (W/'sweep_scores.jsonl').read_text().splitlines()]
    seen = {tuple(r['order']) for r in rows}
    proposals = {}
    for r in rows:
        if r['exact'] and r['score'] <= args.score:
            for order, detail in interleavings(r,rng,args.max_width,args.samples,args.augment):
                if order in seen:
                    continue
                rank = (r['score'], rng.random())
                if order not in proposals or proposals[order][0] > rank:
                    proposals[order] = (rank, detail)
    print('generated',len(proposals),flush=True)
    counts = Counter()
    best = (10**9,0)
    with (W/f'{args.prefix}_scores.jsonl').open('w') as log:
        for order, (_,detail) in sorted(proposals.items(), key=lambda pair: pair[1][0]):
            if time.monotonic() >= end:
                break
            score, exact, ir = allocate(order)
            counts[score if exact else 'unresolved'] += 1
            record = dict(score=score,exact=exact,order=order,**detail)
            log.write(json.dumps(record)+'\n')
            key = (score,detail['span'][1]-detail['span'][0])
            if ir and key < best:
                best = key
                (W/f'{args.prefix}_best.json').write_text(json.dumps(record))
                (W/f'{args.prefix}_best.ir').write_text(ir)
                print('best',score,detail,flush=True)
    print('counts',dict(counts),flush=True)


if __name__=='__main__':
    main()

"""Delay a connected producer region across its partial-sum separator."""
import argparse
from collections import Counter
from itertools import combinations
import json
import random
import time

from separator import W, allocate, base, deps, identity, ops, partials, producer, sem, users


def moves(order, rng, width):
    pos = {op: i for i,op in enumerate(order)}
    emitted = set()
    for p in partials:
        q, = users[p]
        start, stop = pos[p], pos[q]
        if stop-start < 4:
            continue
        # At least one gate feeding the producer must cross with it.
        seeds = [(g,) for g in deps[p]]
        for g in deps[p]:
            seeds.extend((g,f) for f in deps[g])
        seeds.extend(combinations(deps[p],2))
        for seed in seeds:
            for cut in range(start+2,stop+1):
                region = {p,*seed}
                stack = list(region)
                while stack:
                    for consumer in users[stack.pop()]:
                        if pos[consumer]<cut and consumer not in region:
                            stack.append(consumer)
                            region.add(consumer)
                if not 2<=len(region)<=width:
                    continue
                boundary = {
                    ops[j].dest for j in region
                    if any(t not in region for t in users[j]) or ops[j].dest in base.outputs
                }
                incoming = {v for j in region for v in ops[j].srcs if producer.get(v) not in region}
                if len(boundary | incoming)>7 or any(producer.get(v) is not None and
                                                    pos[producer[v]]>=cut for v in incoming):
                    continue
                body = sorted(region,key=pos.__getitem__)
                pre = [i for i in order[:cut] if i not in region]
                proposal = tuple(pre+body+list(order[cut:]))
                new_span = proposal.index(q)-proposal.index(p)
                if proposal in emitted or new_span >= stop-start:
                    continue
                emitted.add(proposal)
                record = dict(partial=p,consumer=q,cut=cut,span=[stop-start,new_span],
                              boundary=sorted(boundary),inputs=sorted(incoming),
                              direction='delay',region=body)
                # Sample both long shifts and small moves near the incumbent.
                gain = stop-start-new_span
                rank = (rng.random() * (1+gain/12), len(boundary | incoming))
                yield rank,proposal,record


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=int,default=120)
    ap.add_argument('--prefix',default='producer')
    ap.add_argument('--width',type=int,default=9)
    args = ap.parse_args()
    stop = time.monotonic()+args.seconds
    rng = random.Random(121)
    candidates = sorted(moves(identity,rng,args.width))
    best = (10**9,0)
    counts = Counter()
    print('generated',len(candidates),flush=True)
    with (W/f'{args.prefix}_scores.jsonl').open('w') as log:
        for _,order,record in candidates:
            if time.monotonic()>=stop:
                break
            score, exact, ir = allocate(order)
            counts[score if exact else 'unresolved'] += 1
            record.update(score=score,exact=exact,order=order)
            log.write(json.dumps(record)+'\n')
            key = score, record['span'][1]-record['span'][0]
            if ir and key<best:
                best = key
                (W/f'{args.prefix}_best.json').write_text(json.dumps(record))
                (W/f'{args.prefix}_best.ir').write_text(ir)
                print('best',score,{k:v for k,v in record.items() if k!='order'},flush=True)
    print('counts',dict(counts),flush=True)


if __name__=='__main__':
    main()

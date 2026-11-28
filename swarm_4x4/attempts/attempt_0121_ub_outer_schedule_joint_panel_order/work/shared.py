"""Weave two producer-consumer chains connected by a shared staged operand."""
import argparse
from collections import Counter
from itertools import combinations
import json
import random
import time

from separator import W, allocate, deps, identity, n, ops, producer


def pairs(rows):
    for a,b in combinations(rows,2):
        left,right = set(a['region']),set(b['region'])
        if left & right or a['partial']==b['partial']:
            continue
        touched_a = {v for i in left for v in ops[i].srcs}
        touched_b = {v for i in right for v in ops[i].srcs}
        connector = touched_a & touched_b
        core = left|right
        boundary = {v for i in core for v in ops[i].srcs if producer.get(v) not in core}
        if len(boundary)>7 or not connector:
            continue
        cut = min(a['cut'],b['cut'])
        lo,hi = min(cut,min(core)),max(core)+1
        if hi-lo>32 or abs(a['cut']-b['cut'])>14:
            continue
        background = tuple(i for i in range(lo,hi) if i not in core)
        yield a,b,sorted(connector),sorted(boundary),lo,hi,(tuple(sorted(left)),tuple(sorted(right)),background)


def weave(chains, lo, hi, rng):
    paths = [iter(seq) for seq in chains]
    heads = [next(it,None) for it in paths]
    done = (1<<lo)-1
    out = []
    spread = rng.choice((1.5,3,6,12))
    for _ in range(lo,hi):
        ready = [c for c,g in enumerate(heads) if g is not None and all(done&(1<<d) for d in deps[g])]
        assert ready
        c = min(ready,key=lambda j: heads[j] + spread*rng.uniform(-1,1))
        g = heads[c]
        out.append(g)
        done |= 1<<g
        heads[c] = next(paths[c],None)
    return identity[:lo]+tuple(out)+identity[hi:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=int,default=130)
    ap.add_argument('--prefix',default='shared')
    args = ap.parse_args()
    stop = time.monotonic()+args.seconds
    rng = random.Random(121)
    best = (10**9,0)
    counts = Counter()
    rows = [json.loads(line) for line in (W/'sweep_scores.jsonl').read_text().splitlines()]
    seen = {tuple(r['order']) for r in rows}
    eligible = list(pairs([r for r in rows if r['exact'] and r['score']<=668]))
    print('eligible pairs',len(eligible),flush=True)
    with (W/f'{args.prefix}_scores.jsonl').open('w') as log:
        for _ in range(250000):
            if time.monotonic()>=stop:
                break
            a,b,connector,boundary,lo,hi,chains = rng.choice(eligible)
            order = weave(chains,lo,hi,rng)
            if order in seen:
                continue
            changes = [order.index(r['consumer'])-order.index(r['partial']) for r in (a,b)]
            if any(span >= r['consumer']-r['partial'] for r,span in zip((a,b),changes)):
                continue
            seen.add(order)
            score,exact,ir = allocate(order)
            counts[score if exact else 'unresolved'] += 1
            record = dict(a,score=score,exact=exact,order=order,connector=connector,boundary=boundary,
                          region=sorted(a['region']+b['region']),other_partial=b['partial'],
                          span=[a['consumer']-a['partial'],changes[0]],
                          other_span=[b['consumer']-b['partial'],changes[1]])
            log.write(json.dumps(record)+'\n')
            key = (score, sum(changes)-a['consumer']+a['partial']-b['consumer']+b['partial'])
            if ir and key < best:
                best = key
                (W/f'{args.prefix}_best.ir').write_text(ir)
                (W/f'{args.prefix}_best.json').write_text(json.dumps(record))
                print('best',score,{k:v for k,v in record.items() if k!='order'},flush=True)
    print('counts',dict(counts),flush=True)


if __name__ == '__main__':
    main()

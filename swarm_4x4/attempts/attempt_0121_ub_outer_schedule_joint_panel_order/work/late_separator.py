"""Free the staged A[2,3] at the C[2,0] separator using two adjacent consumers."""
import argparse
from collections import Counter
import json
import random
import time

from separator import W, allocate, deps, identity, n, ops, producer, sem


def schedules(rng, lo, hi, region):
    background = [i for i in range(lo,hi) if i not in region]
    before = set(range(lo))
    pending = set(region)

    def visit(bg_idx, path):
        if len(path)==hi-lo:
            yield tuple(path)
            return
        ready = [i for i in pending if all(d in before for d in deps[i])]
        if bg_idx<len(background) and all(d in before for d in deps[background[bg_idx]]):
            ready.append(background[bg_idx])
        rng.shuffle(ready)
        for i in ready:
            in_region = i in pending
            if in_region:
                pending.remove(i)
            before.add(i)
            yield from visit(bg_idx+int(not in_region),[*path,i])
            before.remove(i)
            if in_region:
                pending.add(i)
    yield from visit(0,[])


def sampled_schedules(rng, lo, hi, region):
    background = [i for i in range(lo,hi) if i not in region]
    for _ in range(250_000):
        completed = set(range(lo))
        pending = set(region)
        bg_idx = 0
        spread = rng.choice((2,4,6,8,12))
        bias = {128: rng.uniform(-7,0),134: rng.uniform(-9,-2)}
        path = []
        while len(path)<hi-lo:
            ready = [i for i in pending if all(d in completed for d in deps[i])]
            if bg_idx<len(background) and all(d in completed for d in deps[background[bg_idx]]):
                ready.append(background[bg_idx])
            i = min(ready,key=lambda g: g+bias.get(g,0)+spread*rng.uniform(-1,1))
            if i in pending:
                pending.remove(i)
            else:
                bg_idx += 1
            completed.add(i)
            path.append(i)
        yield tuple(path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=int,default=100)
    ap.add_argument('--sample',action='store_true')
    args = ap.parse_args()
    end = time.monotonic()+args.seconds
    rng = random.Random(121)
    p,q = 62,134
    cut = 126
    region = {121,122,123,124,127,128,134}
    lo,hi = 118,n
    boundary = sorted({v for i in region for v in ops[i].srcs if producer.get(v) not in region})
    assert len(boundary)==7
    print('region',sorted(region),'separator',[(v,sem[v]) for v in boundary],flush=True)
    a_value = next(v for v in ops[128].srcs if sem[v]==('A',2,3))
    a_reads = [i for i,op in enumerate(ops) if a_value in op.srcs]
    counts = Counter()
    seen = set()
    for f in W.glob('*_scores.jsonl'):
        for line in f.read_text().splitlines():
            try:
                seen.add(tuple(json.loads(line)['order']))
            except json.JSONDecodeError:
                continue
    best = (10**9,0)
    prefix = 'late_sample' if args.sample else 'late'
    generate = sampled_schedules if args.sample else schedules
    with (W/f'{prefix}_scores.jsonl').open('w') as log:
        for weave in generate(rng,lo,hi,region):
            if time.monotonic()>=end:
                break
            order = identity[:lo]+weave+identity[hi:]
            pos = {gate:j for j,gate in enumerate(order)}
            a_release = max(pos[i] for i in a_reads)
            if order in seen or pos[q]>=q or a_release>=max(a_reads) or pos[128]>=cut+1:
                continue
            seen.add(order)
            score, exact, ir = allocate(order)
            counts[score if exact else 'unresolved'] += 1
            record = dict(partial=p,consumer=q,cut=cut,region=sorted(region),span=[q-p,pos[q]-pos[p]],
                          release=[max(a_reads),a_release],order=order,score=score,exact=exact,
                          boundary=boundary,direction='advance')
            log.write(json.dumps(record)+'\n')
            key = score, pos[q]-q
            if ir and key<best:
                best = key
                (W/f'{prefix}_best.json').write_text(json.dumps(record))
                (W/f'{prefix}_best.ir').write_text(ir)
                print('best',score,{k:v for k,v in record.items() if k!='order'},flush=True)
    print('counts',dict(counts),flush=True)


if __name__ == '__main__':
    main()

"""Re-anchor connected separator moves on low-cost traces using tier pressure."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import time

from separator import W, allocate, base, ea, identity, moves as advances, ops, producer
from producer import moves as delays


def old_tiers(order):
    score, exact, ir = allocate(order)
    if not exact or ir is None:
        return None
    _, placement = ea.parse_ir_to_ssa(ir)
    values = [*range(32), *(ops[i].dest for i in order)]
    return {v:ea.addr_cost(placement[j]) for j,v in enumerate(values)}


def pressure(order, tiers):
    remaining = Counter(base.outputs)
    for op in ops:
        remaining.update(op.srcs)
    live = [0]*8
    for v in range(32):
        live[tiers[v]] += 1
    excess = 0
    peak = 0
    for i in order:
        op = ops[i]
        changed = {tiers[op.dest]}
        for v in op.srcs:
            remaining[v] -= 1
            if remaining[v] == 0:
                t = tiers[v]
                live[t] -= 1
                changed.add(t)
        if remaining[op.dest]:
            live[tiers[op.dest]] += 1
        overflow = sum(max(0,live[t]-(2*t-1)) for t in changed)
        excess += overflow
        peak = max(peak,overflow)
    return peak,excess


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=int,default=160)
    ap.add_argument('--prefix',default='beam')
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('logs',nargs='+',type=Path)
    args = ap.parse_args()
    stop = time.monotonic()+args.seconds
    rng = random.Random(121)
    scanned = {identity}
    pool = {}
    for f in args.logs:
        for line in f.read_text().splitlines():
            try:
                record = json.loads(line)
            except json.JSONDecodeError:
                continue
            order = tuple(record['order'])
            scanned.add(order)
            if record['score']<=args.cap and record['exact']:
                pool[order] = record['score']
    todo = sorted(pool,key=lambda order:(pool[order],rng.random()))
    counts = Counter()
    best = (10**9,0)
    print('anchor pool',len(todo),'known traces',len(scanned),flush=True)
    with (W/f'{args.prefix}_scores.jsonl').open('w') as log:
        while todo and time.monotonic()<stop:
            anchor = todo.pop(0)
            tiers = old_tiers(anchor)
            if tiers is None:
                continue
            detail_by_order = {}
            for _,order,detail in (*advances(anchor,rng,8,2),*delays(anchor,rng,6)):
                if order in scanned or order in detail_by_order:
                    continue
                gain = detail['span'][0]-detail['span'][1]
                if gain>15:
                    continue
                detail_by_order[order] = ((*pressure(order,tiers),rng.random()),detail)
            for order, (rank,detail) in sorted(detail_by_order.items(),key=lambda item:item[1][0])[:70]:
                if time.monotonic()>=stop:
                    break
                scanned.add(order)
                score,exact,ir = allocate(order)
                counts[score if exact else 'unresolved'] += 1
                record = dict(score=score,exact=exact,order=order,anchor=anchor,**detail)
                log.write(json.dumps(record)+'\n')
                key = score, detail['span'][1]-detail['span'][0]
                if ir and key<best:
                    best = key
                    (W/f'{args.prefix}_best.json').write_text(json.dumps(record))
                    (W/f'{args.prefix}_best.ir').write_text(ir)
                    print('best',score,detail,flush=True)
                if ir and score<=args.cap:
                    todo.append(order)
            if (sum(counts.values())//70)%10==0:
                print('progress',sum(counts.values()),'queue',len(todo),flush=True)
    print('counts',dict(counts),flush=True)


if __name__ == '__main__':
    main()

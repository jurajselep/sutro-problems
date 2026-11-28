"""Replay promising schedules without restricting the address tiers."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import time

from separator import W, allocate, identity


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=int,default=120)
    ap.add_argument('--threshold',type=int,default=667)
    ap.add_argument('logs',nargs='+',type=Path)
    args = ap.parse_args()
    stop = time.monotonic()+args.seconds
    rng = random.Random(121)
    seen = set()
    rows = [(665,0,dict(score=665,order=identity))]
    for f in args.logs:
        for line in f.read_text().splitlines():
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue
            order = tuple(row['order'])
            if row['score']<=args.threshold and row['exact'] and order not in seen:
                seen.add(order)
                rows.append((row['score'],rng.random(),row))
    print('queued',len(rows),flush=True)
    counts = Counter()
    best = 665
    for previous,_,row in sorted(rows):
        if time.monotonic()>=stop:
            break
        score, exact, ir = allocate(row['order'],wide=True,time_limit=2)
        if exact:
            assert score<=previous
        counts[f'{previous}->{score}' if exact else 'unresolved'] += 1
        if ir and score<best:
            best = score
            row.update(score=score,exact=exact)
            (W/'wide_best.json').write_text(json.dumps(row))
            (W/'wide_best.ir').write_text(ir)
            print('best',score,{k:v for k,v in row.items() if k not in ('order','anchor')},flush=True)
    print('counts',dict(counts),flush=True)


if __name__ == '__main__':
    main()

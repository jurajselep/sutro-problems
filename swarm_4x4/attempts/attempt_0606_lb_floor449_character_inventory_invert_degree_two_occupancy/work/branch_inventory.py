"""Subtract branch supports and invert the remaining degree-one/two occupancy."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

work = Path(__file__).resolve().parent
directions = range(1, 16)

def possible_spectra(high, near, spare, branches):
    assert spare in (0, 1) and all(k in (3, 4) for k in branches)
    # A degree-three branch at full rank misses precisely its annihilator.
    # Losing rank at degree four loses one visible selector. At degree
    # three the loss would be two; at degrees one/two it would be >=4.
    masks = [(f,) for f in directions]
    degree_three = [masks for k in branches if k == 3]
    budgets = [()] if not spare else []
    if spare:
        budgets.extend((f,) for f in directions if high & 1 << f)
        if 4 in branches:
            budgets.extend((f,) for f in directions)
    base = [0] + [32 + 2*((high >> f) & 1) + ((near >> f) & 1) - len(branches)
                  for f in directions]
    for misses in product(*degree_three):
        for bonus in set(budgets):
            residual = base[:]
            for (f,) in misses:
                residual[f] += 1
            for f in bonus:
                residual[f] += 1
            yield residual

def census():
    data = next(work.parents[1].glob('attempt_0601*/work/live.jsonl'))
    kept = []; rejected = []; counts = Counter()
    for case in map(json.loads, data.read_text().splitlines()):
        p, d, c, high, near, spare, leaves, pairs, branches = case
        if p < 39:
            continue
        outputs = {}
        for residual in possible_spectra(high, near, spare, branches):
            assert sum(residual) == 8*leaves + 12*pairs
            words = [2*sum(residual[f] for f in directions if (f&t).bit_count()%2)
                     -sum(residual) for t in directions]
            if all(x >= 0 and x%4 == 0 for x in words):
                m = [x//4 for x in words]
                assert sum(m) == 2*leaves+3*pairs
                assert all(sum(x for t,x in enumerate(m,1) if (f&t).bit_count()%2)
                           == 2*residual[f] for f in directions)
                outputs[tuple(residual)] = m
        counts[p,bool(outputs)] += 1
        if outputs:
            kept.append([case, [[r,w] for r,w in sorted(outputs.items())]])
        else:
            rejected.append(case)
    for name,rows in [('branch-survive',kept),('branch-eliminated',rejected)]:
        (work/(name+'.jsonl')).write_text(''.join(json.dumps(r)+'\n' for r in rows))
    print(sorted(counts.items()),flush=True)
if __name__ == '__main__':
    census()

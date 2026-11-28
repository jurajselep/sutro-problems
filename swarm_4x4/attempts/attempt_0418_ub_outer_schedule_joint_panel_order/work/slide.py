"""Slide precedence-closed packets across a cut, holding complement order fixed."""
from collections import Counter
import json
from pathlib import Path
import random
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[2].glob('attempts/attempt_0352*/work'))))
from shuffle import Trace, members, mask

def packets(trace, max_size):
    for p, q in trace.targets:
        for advance, endpoint, links in [(True, q, trace.pred), (False, p, trace.succ)]:
            gaps = range(p+1, q-1) if advance else range(p+3, q+1)
            for gap in gaps:
                side = mask(range(gap, trace.n) if advance else range(gap))
                core = 1 << endpoint
                fringe = core
                while fringe:
                    step = 0
                    for op in members(fringe):
                        step |= links[op]
                    fringe = step & side & ~core
                    core |= fringe
                if not 2 <= core.bit_count() <= max_size:
                    continue
                if (core >> (p if advance else q)) & 1:
                    continue
                region = list(members(core))
                # Move relative to the retained operation at the insertion gap.
                prefix = [i for i in range(gap) if not core >> i & 1]
                suffix = [i for i in range(gap, trace.n) if not core >> i & 1]
                order = tuple(prefix + region + suffix)
                pos = {op:i for i,op in enumerate(order)}
                if pos[q]-pos[p] >= q-p:
                    continue
                shared_cuts = range(pos[endpoint]+1, endpoint+1) if advance else range(endpoint+1,pos[endpoint]+1)
                for cut in shared_cuts:
                    crossing = mask(i for i in region if (i < cut) != (pos[i] < cut))
                    if crossing != core:
                        continue
                    separator = list(members(trace.boundary_at(crossing,cut)))
                    if not 1 <= len(separator) <= 5:
                        continue
                    yield order, dict(target=[p,q], region=region, cut=cut,
                                      separator=separator, span=pos[q]-pos[p], gap=gap)
                    break

def pressure(trace, order):
    reads = [0]*len(trace.sem)
    for op in trace.ops:
        for v in op.srcs:
            reads[v] += 1
    for v in trace.pg.outputs:
        reads[v] += 1
    live = trace.base
    overflow = span = 0
    for i in order:
        for v in trace.ops[i].srcs:
            reads[v] -= 1
            if reads[v] == 0:
                live &= ~(1 << v)
        live |= trace.dest[i]
        span += live.bit_count()
        overflow += sum(max(0,(live&t).bit_count()-2*j-1)**2 for j,t in enumerate(trace.tier_masks))
    return overflow, span

def main():
    trace = Trace((WORK/'control.ir').read_text())
    rng = random.Random(418)
    pool = {}
    for order, detail in packets(trace, 10):
        rank = (pressure(trace,order), detail['span']-detail['target'][1]+detail['target'][0], rng.random())
        if order not in pool or rank < pool[order][0]:
            pool[order] = rank,detail
    print('unique', len(pool), flush=True)
    best = (float('inf'),0)
    counts = Counter()
    label = sys.argv[1]
    for order,(rank,detail) in sorted(pool.items(),key=lambda item:item[1][0])[:int(sys.argv[2])]:
        cost,ir,_ = trace.exact(order, True)
        counts[cost] += 1
        if cost is None:
            continue
        gain = detail['target'][1]-detail['target'][0]-detail['span']
        if (cost,-gain) < best:
            best = cost,-gain
            detail.update(score=cost,order=order, crossed=detail['region'])
            (WORK/f'{label}.ir').write_text(ir)
            (WORK/f'{label}.json').write_text(json.dumps(detail)+'\n')
            print('best',cost,gain,{k:v for k,v in detail.items() if k!='order'},flush=True)
    print(counts,flush=True)

if __name__ == '__main__':
    main()

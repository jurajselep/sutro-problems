"""Retiming both ends of a partial with separate precedence-closed slides."""
from collections import Counter, defaultdict
import json
import random
import sys

from slide import Trace, WORK, mask, members, packets, pressure
from shared import closure


def delayed(trace, max_size):
    for p,q in trace.targets:
        for gap in range(p+4,min(q+1,p+19)):
            side = (1 << gap)-1
            initial = 1 << p
            visited = {initial}
            pending = [initial]
            while pending:
                region = pending.pop()
                local = list(members(region))
                prefix = [i for i in range(gap) if not region>>i&1]
                if prefix and len(prefix)>p and len(local)>1:
                    order = tuple(prefix+local+list(range(gap,trace.n)))
                    for cut in range(max(local)+1,len(prefix)+1):
                        sep = list(members(trace.boundary_at(region,cut)))
                        if 1 <= len(sep) <= 5:
                            yield order,dict(target=[p,q],region=local,cut=cut,
                                             separator=sep,gap=gap)
                            break
                if len(local)>=max_size:
                    continue
                fringe = 0
                for i in local:
                    fringe |= trace.neighbors[i]
                for neighbor in members(fringe & side & ~region):
                    if neighbor < p-15:
                        continue
                    grow = region | closure(trace.succ,side,neighbor)
                    if q not in members(grow) and grow.bit_count()<=max_size and grow not in visited:
                        visited.add(grow)
                        pending.append(grow)


def variants(trace, max_size):
    windows = defaultdict(lambda:([],[]))
    for order, detail in packets(trace, max_size):
        p,q = detail['target']
        advancing = q in detail['region']
        if advancing:
            windows[p,q][1].append((order,detail))
    for order,detail in delayed(trace,min(max_size,7)):
        windows[tuple(detail['target'])][0].append((order,detail))
    for (p,q),(early,late) in windows.items():
        for (lo_order,lo),(hi_order,hi) in ((a,b) for a in early for b in late):
            lo_ops,hi_ops = lo['region'],hi['region']
            if lo['gap']>hi['gap'] or mask(lo_ops)&mask(hi_ops):
                continue
            skip = set(lo_ops)|set(hi_ops)
            order = []
            for i in range(trace.n+1):
                if i == lo['gap']:
                    order.extend(lo_ops)
                if i == hi['gap']:
                    order.extend(hi_ops)
                if i < trace.n and i not in skip:
                    order.append(i)
            pos = {i:k for k,i in enumerate(order)}
            if any(pos[i]>=pos[j] for i in skip for j in members(trace.succ[i])):
                continue
            if any(pos[i]<=pos[j] for i in skip for j in members(trace.pred[i])):
                continue
            if any(not all((i < detail['cut']) != (pos[i] < detail['cut']) for i in detail['region'])
                   for detail in (lo,hi)):
                continue
            assert pos[q]-pos[p] < q-p
            yield tuple(order),dict(target=[p,q],lo=lo,hi=hi,span=pos[q]-pos[p],
                                    gain=q-p-pos[q]+pos[p])

def main():
    trace = Trace((WORK/'control.ir').read_text())
    rng = random.Random(418)
    pool = {}
    for order,detail in variants(trace,int(sys.argv[3])):
        rank = (pressure(trace,order),-detail['gain'],rng.random())
        if order not in pool or rank < pool[order][0]:
            pool[order] = rank,detail
    print('unique',len(pool),flush=True)
    best = (float('inf'),0)
    counts = Counter()
    label = sys.argv[1]
    for order,(_,detail) in sorted(pool.items(),key=lambda e:e[1][0])[:int(sys.argv[2])]:
        cost, ir, _ = trace.exact(order,True)
        counts[cost] += 1
        if cost is not None and (cost,-detail['gain']) < best:
            best = (cost,-detail['gain'])
            detail.update(score=cost,order=order)
            (WORK/f'{label}.ir').write_text(ir)
            (WORK/f'{label}.json').write_text(json.dumps(detail)+'\n')
            print('best',cost,{k:v for k,v in detail.items() if k!='order'},flush=True)
    print(counts,flush=True)

if __name__=='__main__':
    main()

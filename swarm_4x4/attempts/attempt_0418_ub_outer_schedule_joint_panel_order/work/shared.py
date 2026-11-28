"""Move two partial-sum endpoints together when their closures share a gate."""
from collections import Counter
from itertools import combinations
import json
import random
import sys

from slide import Trace, WORK, mask, members, pressure

def closure(links, side, endpoint):
    result = 1 << endpoint
    pending = result
    while pending:
        op = (pending & -pending).bit_length()-1
        pending ^= 1 << op
        extra = links[op] & side & ~result
        result |= extra
        pending |= extra
    return result

def variants(trace, size, width):
    for advance in (True, False):
        links = trace.pred if advance else trace.succ
        for gap in range(1,trace.n):
            side = mask(range(gap,trace.n) if advance else range(gap))
            targets = {}
            for p,q in trace.targets:
                if not p < gap <= q:
                    continue
                endpoint = q if advance else p
                if abs(endpoint-gap) > width:
                    continue
                region = closure(links,side,endpoint)
                if region.bit_count() < size:
                    targets[p,q] = region
            for ((p,q),r1),((a,b),r2) in combinations(targets.items(),2):
                if not r1 & r2 or r1 == r2:
                    continue
                region = r1|r2
                if region.bit_count()>size:
                    continue
                if region & mask([p,a] if advance else [q,b]):
                    continue
                prefix = [i for i in range(gap) if not region>>i&1]
                suffix = [i for i in range(gap,trace.n) if not region>>i&1]
                # Each individual closure gives a legal split of the shared packet.
                if advance:
                    local_orders = [list(members(region)),
                                    [*members(r1),*members(r2&~r1)],
                                    [*members(r2),*members(r1&~r2)]]
                else:
                    local_orders = [list(members(region)),
                                    [*members(r2&~r1),*members(r1)],
                                    [*members(r1&~r2),*members(r2)]]
                for local in local_orders:
                    order = tuple(prefix+local+suffix)
                    pos = {op:i for i,op in enumerate(order)}
                    gains = [j-i-pos[j]+pos[i] for i,j in [(p,q),(a,b)]]
                    if min(gains)<=0:
                        continue
                    first_cut = len(prefix)+len(local) if advance else max(local)+1
                    last_cut = min(local) if advance else len(prefix)
                    if first_cut>last_cut:
                        continue
                    for cut in range(first_cut,last_cut+1):
                        assert all((i<cut)!=(pos[i]<cut) for i in local)
                        separator = list(members(trace.boundary_at(region,cut)))
                        if not 1<=len(separator)<=6:
                            continue
                        assert all(pos[i]>pos[j] for i in local for j in members(trace.pred[i]))
                        yield order,dict(target=[p,q],other=[a,b],region=list(members(region)),
                                         cut=cut,separator=separator,span=pos[q]-pos[p],
                                         gains=gains,gap=gap)
                        break

def main():
    trace = Trace((WORK/'control.ir').read_text())
    rng = random.Random(418)
    pool = {}
    limit = int(sys.argv[2])
    label = sys.argv[1]
    for order,detail in variants(trace, int(sys.argv[3]), int(sys.argv[4])):
        rank = (pressure(trace,order),-sum(detail['gains']),rng.random())
        if order not in pool or rank < pool[order][0]:
            pool[order] = rank,detail
    print('unique',len(pool),flush=True)
    best = (float('inf'),0)
    counts = Counter()
    for order, (_,detail) in sorted(pool.items(),key=lambda e:e[1][0])[:limit]:
        cost, ir, _ = trace.exact(order,True)
        counts[cost] += 1
        if cost is None:
            continue
        if (cost,-sum(detail['gains'])) < best:
            best = cost,-sum(detail['gains'])
            detail.update(score=cost,order=order,crossed=detail['region'])
            (WORK/f'{label}.ir').write_text(ir)
            (WORK/f'{label}.json').write_text(json.dumps(detail)+'\n')
            print('best',cost,{k:v for k,v in detail.items() if k!='order'},flush=True)
    print(counts,flush=True)

if __name__ == '__main__':
    main()

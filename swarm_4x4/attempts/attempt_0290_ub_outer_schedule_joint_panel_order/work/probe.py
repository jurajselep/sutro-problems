import argparse
from separator import *

def region_orders():
    """Enumerate connected cuts, including copies and multiply-add ancestors."""
    for p, q in targets:
        if q-p < 16:
            continue
        for seed, forbidden, direction in [(p, q, 1), (q, p, -1)]:
            seen = set()
            pending = [frozenset([seed])]
            while pending:
                region = pending.pop()
                if region in seen:
                    continue
                seen.add(region)
                incoming = boundary(region)
                if len(incoming) <= 6 and len(region) >= 2:
                    yield p, q, direction, region, incoming
                if len(region) < 6:
                    neighbors = set.union(*(pred[i] | succ[i] for i in region))
                    # Keep final reductions outside an extending producer region.
                    pending.extend(region | {i} for i in neighbors - region - {forbidden}
                                   if abs(i-seed) < 44)

def trials():
    for p,q,direction,region,incoming in region_orders():
        body = sorted(region)
        fixed = [i for i in identity if i not in region]
        cut_for = {i:k for k,i in enumerate(fixed)}
        lo = max((cut_for[i]+1 for j in region for i in pred[j]-region), default=0)
        hi = min((cut_for[i] for j in region for i in succ[j]-region), default=len(fixed))
        ref = p if direction == 1 else q
        for cut in range(lo, hi+1):
            new_pos = cut + body.index(ref)
            if (new_pos-ref)*direction <= 0:
                continue
            order = tuple(fixed[:cut]+body+fixed[cut:])
            other = q if direction == 1 else p
            other_pos = cut_for[other] + (len(body) if cut <= cut_for[other] else 0)
            span = (other_pos-new_pos)*direction
            if span >= q-p:
                continue
            crossing = (ref + new_pos)//2
            live = {v for v in incoming if producer.get(v, -1) < crossing
                    <= max(uses[v])}
            if not live:
                continue
            yield order, dict(region=body, target=[p,q], cut=cut, crossing=crossing,
                              separator=sorted(live), boundary=sorted(incoming),
                              span=span, gain=q-p-span, direction=direction)

def pressure(order):
    # Rank by total per-cut overload under the incumbent coloring.
    pos = {i:g for g,i in enumerate(order)}
    tiers = {v:ea.addr_cost(a) for v,a in addresses.items()}
    diff = [[0]*(n+2) for _ in range(8)]
    for v,tier in tiers.items():
        start = pos[producer[v]]+1 if v in producer else 0
        stop = n+1 if v in base.outputs else max(pos[i] for i in uses[v])+1
        diff[tier][start] += 1
        diff[tier][stop] -= 1
    return sum(sum(max(0,live-(2*t-1)) for live in itertools.accumulate(diff[t]))
               for t in range(1,8))

def save(name, score, ir, order, detail):
    (W/f'{name}.json').write_text(json.dumps(dict(detail,order=order,score=score),indent=2))
    (W/f'{name}.ir').write_text(ir)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('name')
    ap.add_argument('--limit',type=int,default=60)
    args = ap.parse_args()
    rng = random.Random(290)
    seen = {}
    for order,detail in trials():
        if order not in seen or detail['gain'] > seen[order]['gain']:
            seen[order]=detail
    ranked = defaultdict(list)
    for order,detail in seen.items():
        rank = (pressure(order), -detail['gain'], rng.random())
        ranked[tuple(detail['target']),detail['direction']].append((rank,order,detail))
    print('generated',len(seen),'groups',len(ranked),flush=True)
    for bucket in ranked.values():
        bucket.sort(reverse=True)
    counts = Counter()
    best = (999,0)
    for i in range(args.limit):
        buckets = [bucket for bucket in ranked.values() if bucket]
        if not buckets:
            break
        _,order,detail=buckets[i%len(buckets)].pop()
        score,ir=allocate(order)
        counts[score] += 1
        if score is not None and (score,-detail['gain']) < best:
            best = (score,-detail['gain'])
            save(args.name,score,ir,order,detail)
            print('best',i,score,detail,flush=True)
    print('counts',dict(counts),flush=True)

if __name__ == '__main__':
    main()

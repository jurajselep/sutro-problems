"""Move an SSA separator region across two nearby cuts, allowing interior reordering."""
import argparse
from heapq import nsmallest
from probe import *

def topological(region):
    if not region:
        yield ()
        return
    for i in sorted(region):
        if not pred[i] & region:
            for suffix in topological(region-{i}):
                yield (i,) + suffix

def edges(region, fixed_pos):
    lo = [max((fixed_pos[x] + 1 for x in pred[i] - region), default=0)
          for i in identity]
    hi = [min((fixed_pos[x] for x in succ[i] - region), default=len(fixed_pos))
          for i in identity]
    return lo, hi

def staggered(radius):
    for p,q,direction,region,incoming in region_orders():
        ref = p if direction == 1 else q
        other = q if direction == 1 else p
        fixed = tuple(i for i in identity if i not in region)
        fixed_pos = {i:g for g,i in enumerate(fixed)}
        lo, hi = edges(region, fixed_pos)
        for body in topological(region):
            for split in range(1,len(body)):
                left,right = body[:split],body[split:]
                if min(len(left),len(right)) != 1:
                    continue
                # Let a singleton cross independently, e.g. capture before
                # an unrelated gate and drain the remaining branch afterward.
                lower_left, upper_left = max(lo[i] for i in left), min(hi[i] for i in left)
                lower_right, upper_right = max(lo[i] for i in right), min(hi[i] for i in right)
                pivot = body.index(ref)
                for a in range(lower_left,upper_left+1):
                    for b in range(max(a+1,lower_right), min(a+radius,upper_right)+1):
                        new_pos = (a if pivot < split else b) + pivot
                        if (new_pos-ref)*direction <= 0:
                            continue
                        other_pos = fixed_pos[other] + (split if a<=fixed_pos[other] else 0)
                        other_pos += len(right) if b<=fixed_pos[other] else 0
                        span = (other_pos-new_pos)*direction
                        if span >= q-p:
                            continue
                        crossing = (ref + new_pos)//2
                        live = {v for v in incoming if producer.get(v,-1) < crossing <= max(uses[v])}
                        if live:
                            order=fixed[:a]+left+fixed[a:b]+right+fixed[b:]
                            yield order, dict(region=body,target=[p,q],cuts=[a,b],split=split,
                                              crossing=crossing,separator=sorted(live),
                                              boundary=sorted(incoming),span=span,
                                              gain=q-p-span,direction=direction)

def clique_key(order):
    """Use stable SSA names, so allocation-equivalent schedules share the result."""
    position = {i:j for j,i in enumerate(order)}
    start = [0]*(n+2)
    end = [0]*(n+2)
    for v in addresses:
        b = (position[producer[v]]+1) if v in producer else 0
        e = (n+1) if v in base.outputs else max(position[i] for i in uses[v])+1
        start[b] |= 1<<v
        end[e] |= 1<<v
    live=0
    cliques=set()
    for b,e in zip(start,end):
        live = (live & ~e)|b
        if live:
            cliques.add(live)
    largest=[]
    for mask in sorted(cliques,key=lambda m:(-m.bit_count(),m)):
        if all(mask & other != mask for other in largest):
            largest.append(mask)
    return tuple(largest)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--radius',type=int,default=4)
    ap.add_argument('--limit',type=int,default=2400)
    ap.add_argument("--stride",type=int,default=29)
    args=ap.parse_args()
    rng=random.Random(290)
    pool={}
    baseline_key=clique_key(identity)
    buckets=defaultdict(list)
    for order, detail in staggered(args.radius):
        if hash(order) % args.stride:
            continue
        if order not in pool or pool[order]['gain']<detail['gain']:
            pool[order]=detail
    print('generated',len(pool),flush=True)
    cache = {baseline_key:665}
    for order,detail in pool.items():
        key=clique_key(order)
        rank=(pressure(order), -detail['gain'], len(detail['region']), rng.random())
        if key not in cache:
            cache[key]=rank,order,detail
        elif cache[key] != 665 and rank < cache[key][0]:
            cache[key]=rank,order,detail
    print('unique cliques',len(cache),flush=True)
    for v in cache.values():
        if v!=665:
            rank,order,detail=v
            buckets[tuple(detail['target']),detail['direction']].append(v)
    for bucket in buckets.values():
        bucket.sort(reverse=True)
    del cache,pool
    counts=Counter()
    best=(999,0)
    for i in range(args.limit):
        active=[bucket for bucket in buckets.values() if bucket]
        if not active:
            break
        _,order,detail=active[i%len(active)].pop()
        score,ir=allocate(order)
        counts[score]+=1
        if score is not None and (score,-detail['gain'])<best:
            best=score,-detail['gain']
            save('stagger',score,ir,order,detail)
            print('best',i,score,detail,flush=True)
        if i%250==249:
            print('progress',i+1,dict(counts),flush=True)
    print('counts',dict(counts),flush=True)

if __name__=='__main__':
    main()

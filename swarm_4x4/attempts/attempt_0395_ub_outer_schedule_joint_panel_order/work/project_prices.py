"""Replay capacity and slot prices on a wider set of tree schedules."""
from collections import defaultdict
from functools import lru_cache
import heapq
import json


def project(args, dual, capacity_refs, slot_refs, finish, original, slots, leaves, fixed,
            output_paths, intervals_for_path, columns, column_file, column_pool):
    scale,prices = dual
    tiers = range(1,args.tiers+1)
    prefix = {t:[0]*(finish+1) for t in tiers}
    common = 0
    for (t,a),i in capacity_refs.items():
        price = prices.get(i,0)
        prefix[t][a+1] += price
        common -= price*(2*t-1)
    for p in prefix.values():
        for i in range(1,len(p)):
            p[i] += p[i-1]
    slot_price = {slot:prices.get(i,0) for slot,i in slot_refs.items()}
    common -= sum(slot_price.values())

    @lru_cache(None)
    def interval(a,b,weight=1):
        return min(t*weight*scale + p[b]-p[a] for t,p in prefix.items())

    common += sum(interval(a,b,w) for a,b,w in fixed)
    def amount(path,spans):
        return (sum(interval(a,b) for a,b in spans)
                + sum(slot_price.get(s,0) for s,_,_ in path))

    included = defaultdict(set)
    for c,path in columns:
        included[c].add(path)
    restricted = {c:min(amount(p,intervals_for_path(leaves[c],p)) for p in routes)
                  for c,routes in included.items()}
    print('projected restricted bound',common+sum(restricted.values()),flush=True)
    base = {}
    for band in args.expand:
        minima = {}
        add_columns = {}
        count = 0
        for c,roles in original.items():
            domains = [sorted(i for i,(gap,_) in slots.items()
                              if abs(gap-s[0]) <= band) for s,_,_ in roles]
            cost = None
            heap = []
            for path,spans in output_paths(leaves[c],domains):
                count += 1
                value = amount(path,spans)
                if cost is None or value < cost:
                    cost = value
                if (column_file and band == args.expand[-1] and value < restricted[c]
                        and path not in included[c]):
                    item = (-value,path)
                    if len(heap)<args.columns_per_output:
                        heapq.heappush(heap,item)
                    elif item>heap[0]:
                        heapq.heapreplace(heap,item)
            if heap:
                add_columns[c] = [path for _,path in sorted(heap,reverse=True)]
            assert cost is not None
            minima[c] = cost
        if not base:
            base = minima
        bound = common + sum(minima.values())
        print('projected',band,'bound',bound,'scale',scale,'paths',count,
              'losses',{c:base[c]-minima[c] for c in original if base[c]!=minima[c]},
              'excluded',bound>args.cap*scale,flush=True)

    if column_file:
        for c,paths in add_columns.items():
            column_pool.setdefault(str(c),[]).extend(
                [[(*slots[s],a,b) for s,a,b in p] for p in paths])
        column_file.write_text(json.dumps(column_pool,sort_keys=True)+'\n')
        print('added columns',{c:len(paths) for c,paths in add_columns.items()},flush=True)

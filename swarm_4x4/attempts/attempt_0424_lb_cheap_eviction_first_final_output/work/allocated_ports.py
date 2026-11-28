"""Move ports between tiers and allocate the original high-quadratic budget across blocks."""
from itertools import combinations
from math import isqrt
import json
from pathlib import Path
from probe import SOURCE, THRESHOLDS, DIMS

def price(addr):
    return 1+isqrt(addr-1)

def graph_size(graph):
    # Every candidate set contains the sets of later ports in this class.
    # Match the smallest sets first, so earlier choices cannot constrain them.
    matched = 0
    for candidates in reversed(graph):
        if matched < len(candidates):
            matched += 1
    return matched

def measurements(path):
    mem = dict.fromkeys(path['inputs'],False)
    snapshots = []
    last = {}
    ports = []
    for pc,(_,dst,src,q,_) in enumerate(path['events']):
        snapshots.append(mem.copy())
        ports.append([(price(a),mem[a]) for a in src])
        mem[dst] = q
        last[dst] = pc+1
    end = len(ports)
    eligible = sorted(last[a] for a,q in mem.items() if q)
    dsts = [e[1] for e in path['events']]
    nodes = sorted({0,end,*eligible})
    results = []
    pairs = list(combinations(range(1,17),2))
    for s in THRESHOLDS:
        max_price = price(s)
        raw = sum(t>max_price and not q for row in ports for t,q in row)
        quota = sum(t>max_price and q for row in ports for t,q in row)
        edges = {}
        for lo in nodes[:-1]:
            available = {
                "cheap_quad": {a for a,q in snapshots[lo].items() if q and a<=s},
                "high_quad": {a for a,q in snapshots[lo].items() if q and a>s},
                "cheap_linear": {a for a,q in snapshots[lo].items() if not q and a<=s},
            }
            hits = {k: [] for k in available}
            for pc in range(lo,end):
                for _,q in ports[pc]:
                    keys = ("cheap_quad","high_quad") if q else ("cheap_linear",)
                    for k in keys:
                        if available[k]:
                            hits[k].append(available[k].copy())
                for cells in available.values():
                    cells.discard(dsts[pc])
                if pc+1 in nodes:
                    low_q = graph_size(hits["cheap_quad"])
                    high_q = graph_size(hits["high_quad"])
                    low_l = graph_size(hits["cheap_linear"])
                    edges[lo,pc+1] = [
                        [max(0,DIMS[max(0,k-q)]-q-low_l)
                         for q in (low_q+min(high_q,r) for r in range(quota+1))]
                        for k in range(17)]
        edges[end,end] = [[0]*(quota+1) for _ in range(17)]
        pairs_cost = {}
        allocations = [(x,y,quota-x-y) for x in range(quota+1) for y in range(quota-x+1)]
        total = excluded = 0
        common = dict.fromkeys(pairs,100)
        best_worst = 100
        for schedule in combinations(eligible,16):
            total += 1
            best = -raw
            for a,b in pairs:
                left,mid = schedule[a-1],schedule[b-1]
                key = (a,b,left,mid)
                if key not in pairs_cost:
                    p,m,t = edges[0,left][a], edges[left,mid][b-a], edges[mid,end][16-b]
                    pairs_cost[key] = min(p[x]+m[y]+t[z] for x,y,z in allocations)-raw
                margin = pairs_cost[key]
                best = max(best,margin)
                common[a,b] = min(common[a,b],margin)
            excluded += best>0
            best_worst = min(best_worst,best)
        results.append((total,excluded,best_worst,[(a,b,d) for (a,b),d in common.items()]))
    return results

if __name__ == '__main__':
    paths = json.loads(SOURCE.read_text())['paths']
    records = [measurements(p) for p in paths]
    for j,tier in enumerate(THRESHOLDS):
        recs = [row[j] for row in records]
        best = max((min(r[3][k][2] for r in recs),*row[:2]) for k,row in enumerate(recs[0][3]))
        print(tier,'excluded',sum(r[1] for r in recs),'of',sum(r[0] for r in recs),
              'histories entirely excluded',sum(r[0]==r[1] for r in recs),
              'common minimum and pair',best,'worst optimized',min(r[2] for r in recs))
    Path(__file__).with_name('allocated_ports.json').write_text(json.dumps(records,indent=2)+'\n')

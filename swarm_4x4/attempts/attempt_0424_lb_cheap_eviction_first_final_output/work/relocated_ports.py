"""Allow arbitrary same-tier, same-type port remapping at fixed write destinations."""
from collections import defaultdict
from itertools import combinations
from math import isqrt
import json
from pathlib import Path
from probe import SOURCE, THRESHOLDS, DIMS

def price(addr):
    return 1+isqrt(addr-1)

def graph_size(graph):
    owners = {}
    def take(port, seen):
        for a in graph[port] - seen:
            seen.add(a)
            if a not in owners or take(owners[a],seen):
                owners[a] = port
                return True
        return False
    for port in sorted(range(len(graph)), key=lambda i: len(graph[i])):
        take(port, set())
    return len(owners)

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
    caps = {}
    for lo in nodes[:-1]:
        available = defaultdict(set)
        for a,q in snapshots[lo].items():
            available[price(a),q].add(a)
        hit_graph = defaultdict(list)
        for pc in range(lo,end):
            for t in ports[pc]:
                if available[t]:
                    hit_graph[t].append(available[t].copy())
            a = dsts[pc]
            if a in snapshots[lo]:
                available[price(a),snapshots[lo][a]].discard(a)
            if pc+1 in nodes:
                caps[lo,pc+1] = {t: graph_size(graph) for t,graph in hit_graph.items()}
    caps[end,end] = {}
    results = []
    pairs = list(combinations(range(1,17),2))
    for s in THRESHOLDS:
        max_price = price(s)
        raw = sum(t>max_price and not q for row in ports for t,q in row)
        edges = {}
        for edge, inventory in caps.items():
            quad = sum(v for (_,q),v in inventory.items() if q)
            free = quad + sum(v for (t,q),v in inventory.items() if t<=max_price and not q)
            edges[edge] = [max(0,DIMS[max(0,k-quad)]-free) for k in range(17)]
        total = excluded = 0
        common = dict.fromkeys(pairs,100)
        best_worst = 100
        for schedule in combinations(eligible,16):
            total += 1
            best = -raw
            for a,b in pairs:
                left,mid = schedule[a-1],schedule[b-1]
                margin = edges[0,left][a]+edges[left,mid][b-a]+edges[mid,end][16-b]-raw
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
    Path(__file__).with_name('relocated_ports.json').write_text(json.dumps(records,indent=2)+'\n')

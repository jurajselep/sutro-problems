"""Branch on reachable live cuts and reprice the mandatory cliques after each split."""
import argparse
import ast
from collections import Counter
import json
from pathlib import Path
import re
import time

import numpy as np

from shuffle import Trace, WORK, mask, members
from shuffle_exact import Allocation, build_graph, mandatory_cliques

def subgraph(graph, pivot, included, target):
    left,right,layers,edges,live_layers,span = graph
    weights = [{state: int(bool(live_layers[j][k] & target)) for state,k in layer.items()}
               for j,layer in enumerate(layers)]
    n = len(layers)
    forward = [{} for _ in layers]
    start = next(iter(layers[0]))
    forward[0][start] = weights[0][start]
    for j in range(n-1):
        for state,cost in forward[j].items():
            for nxt in edges[j][state]:
                if j+1 == pivot and nxt not in included:
                    continue
                nxt_cost = cost + weights[j+1][nxt]
                if nxt_cost <= span:
                    forward[j+1][nxt] = min(nxt_cost,forward[j+1].get(nxt,nxt_cost))
    if not forward[-1]:
        return None
    back = [{} for _ in layers]
    back[-1] = dict.fromkeys(forward[-1],0)
    adj = [{} for _ in edges]
    for j in reversed(range(n-1)):
        for state,spent in forward[j].items():
            next_states = []
            for nxt in edges[j][state]:
                if nxt not in back[j+1]:
                    continue
                left_cost = weights[j+1][nxt]+back[j+1][nxt]
                if spent+left_cost <= span:
                    next_states.append(nxt)
                    back[j][state] = min(left_cost,back[j].get(state,left_cost))
            if next_states:
                adj[j][state] = next_states
    if not back[0]:
        return None
    new_layers = [{s:i for i,s in enumerate(back[j])} for j in range(n)]
    new_live = [[live_layers[j][layer[s]] for s in new_layers[j]]
                for j,layer in enumerate(layers)]
    return left,right,new_layers,adj,new_live,span

def split(graph, hint):
    _,_,layers,_,live_layers,_ = graph
    caps = np.arange(1,14,2)
    choices = []
    for j,(layer,cliques) in enumerate(zip(layers,live_layers)):
        if len(layer) < 2:
            continue
        scored = []
        for state,clique in zip(layer,cliques):
            cost = float(np.maximum(0,hint[list(members(clique)),:7].sum(axis=0)-caps).sum())
            scored.append((cost,state))
        scored.sort()
        # Prefer a cut whose states overload the relaxed solution, while
        # restricting the larger of the two continuation sets.
        choices.append(((scored[0][0],scored[len(scored)//2][0],-len(scored)),j,scored))
    if choices:
        _,j,scored = max(choices)
        k = len(scored)//2
        return j,{s for _,s in scored[:k]},{s for _,s in scored[k:]}
    return None

def search(trace,alloc,graph,p,q,cutoff,node_limit,deadline):
    target = 1 << trace.ops[p].dest
    graph = subgraph(graph,-1,set(),target)
    pending = [] if graph is None else [graph]
    counts = Counter()
    cache = {}
    best = None
    while pending and sum(counts.values()) < node_limit and time.monotonic() < deadline:
        graph = pending.pop()
        mandatory = tuple(mandatory_cliques(trace,graph))
        if mandatory not in cache:
            cache[mandatory] = alloc.floor(mandatory)
        floor,price = cache[mandatory]
        if floor > cutoff:
            counts['priced'] += 1
            continue
        dividing = split(graph,price[0])
        if dividing is None:
            counts['terminal'] += 1
            status,order = alloc.solve(trace,graph,p,mandatory,price,cutoff,3)
            if order:
                cost,ir,tiers = trace.exact(order,True)
                if cost is not None:
                    if cost <= cutoff:
                        return (order,cost,ir,tiers),counts,len(pending)
                    counts['relaxed_only'] += 1
                else:
                    counts['unresolved'] += 1
            elif status != 'INFEASIBLE':
                counts['unresolved'] += 1
            continue
        counts['split'] += 1
        depth,low,high = dividing
        for side in (high,low):
            child = subgraph(graph,depth,side,target)
            if child is not None:
                pending.append(child)
    return best,counts,len(pending)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('logs',nargs='+',type=Path)
    parser.add_argument('--radius',type=int,default=18)
    parser.add_argument('--nodes',type=int,default=160)
    parser.add_argument('--budget',type=float,default=110)
    parser.add_argument('--tag',default='split')
    parser.add_argument('--score',type=int,default=664)
    parser.add_argument('--gain',type=int,default=1)
    args = parser.parse_args()
    trace = Trace((WORK/'control.ir').read_text())
    alloc = Allocation(trace)
    requests = set()
    for log in args.logs:
        for line in log.read_text().splitlines():
            m = re.match(r'^(\[.*?\]) (\(.*?\)) (\d+) (\d+) UNKNOWN ',line)
            if m:
                a,b,c,d = m.groups()
                requests.add((tuple(ast.literal_eval(a)),*ast.literal_eval(b),int(c),int(d)))
    all_counts = Counter()
    deadline = time.monotonic()+args.budget
    for gates,p,q,endpoint,cut in sorted(requests,key=lambda r:(len(r[0]),r)):
        if time.monotonic() >= deadline:
            break
        r = mask(gates)
        graph = build_graph(trace,r,p,q,endpoint,cut,args.radius,args.gain)
        if graph is None:
            print('empty',gates,p,q,endpoint,cut,flush=True)
            continue
        result,counts,remaining = search(trace,alloc,graph,p,q,args.score,args.nodes,deadline)
        all_counts['closed' if not (remaining or counts['unresolved'] or counts['relaxed_only'] or result) else 'open'] += 1
        all_counts.update(counts)
        print(gates,(p,q),endpoint,cut,dict(counts),'pending',remaining,flush=True)
        if result:
            order,cost,ir,tiers = result
            span = order.index(q)-order.index(p)
            assert span < q-p
            crossed = [i for i in gates if (i<cut) != (order.index(i)<cut)]
            detail = dict(score=cost,order=order,tiers=tiers,region=gates,
                          target=[p,q],span=span,gain=q-p-span,cut=cut,crossed=crossed,
                          separator=list(members(trace.boundary_at(mask(crossed),cut))))
            (WORK/f'{args.tag}.json').write_text(json.dumps(detail,indent=2)+'\n')
            (WORK/f'{args.tag}.ir').write_text(ir)
            break
    print('summary',dict(all_counts),flush=True)

if __name__ == '__main__':
    main()

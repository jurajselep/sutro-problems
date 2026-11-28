"""Allocate all tiers while choosing any legal weave of one connected region."""
import argparse
from collections import defaultdict
import json

from seam import ROOT, W, allocate, base, connected, deps, ea, identity, ops, separator, targets
import sys

sys.path[:0] = [str(next(ROOT.glob(f'attempts/attempt_{i}*/work'))) for i in ('0443','0316','0468')]
from profile_dp import Window, bits
from exchange import mandatory_rows, price, cliques
from zipper468 import filter_graph

from ortools.sat.python import cp_model
import numpy as np
from scipy.optimize import linear_sum_assignment

def pair_rows(window, graph):
    """An edge witnessing a last use before or at a birth permits coalescing."""
    n = len(window.reads)
    born_inside = sum(1 << op.dest for op in window.ops)
    local = window.entry | born_inside
    may_separate = [0] * n
    layers, edges = graph
    producers = [1 << op.dest for op in window.ops]
    for layer, successors in zip(layers, layers[1:]):
        for done, live in layer.items():
            dying = [(i, live & ~successors[target]) for i,target in edges[done]]
            if not any(dead for _,dead in dying):
                continue
            unborn = sum(producers[i] for i in bits(window.full ^ done))
            for _, dead in dying:
                for v in bits(dead):
                    may_separate[v] |= unborn
    adj = [0] * n
    for v in bits(local):
        adj[v] = local & ~may_separate[v] & ~(1 << v)
    for v in bits(local):
        for u in bits(may_separate[v]):
            adj[u] &= ~(1 << v)
    return set(cliques(adj))

def solve(name, region, target, limits, cap, seconds, branch=None, passes=0):
    assert connected(set(region))
    a,b = target
    lo, hi = min(region),max(region)+1
    lo = max(0,min(lo,*(p for p,_ in limits.values()))-2)
    hi = min(len(ops),max(hi,*(q+1 for _,q in limits.values()))+2)
    print('CASE',name,region,target,(lo,hi),limits,branch,flush=True)
    window = Window(base, lo, hi)
    fixed = [i for i in range(lo,hi) if i not in region]
    precedence = list(zip(fixed,fixed[1:]))
    if branch:
        if isinstance(branch,list):
            precedence.extend(branch)
        else:
            precedence.append(branch)
    try:
        graph = window.graph(50000, precedence)
    except ValueError:
        print("EMPTY PRECEDENCE",flush=True)
        return
    if graph is None:
        print('STATE LIMIT',flush=True)
        return
    if not graph[0][-1]:
        print('EMPTY',flush=True)
        return
    graph = filter_graph(graph, lambda depth,state: all(
        (lo + depth > p or not (state >> (i-lo) & 1))
        and (lo + depth <= q or (state >> (i-lo) & 1))
        for i,(p,q) in limits.items()))
    if graph is None:
        print('EMPTY',flush=True)
        return
    for attempt in range(passes+1):
        layers, edges = graph
        rows = set(window.exterior) | mandatory_rows(graph,len(window.ops),len(window.reads)) | pair_rows(window,graph)
        maximal = []
        for row in sorted(rows,key=int.bit_count,reverse=True):
            if not any(row & m == row for m in maximal):
                maximal.append(row)
        peak = max(max(r.bit_count() for r in maximal),
                   max(live.bit_count() for layer in layers for live in layer.values()))
        tiers = (peak + 2)//2
        caps = [2*t-1 for t in range(1,tiers+1)]
        floor, excess, priced = price(window.reads,{row:caps for row in maximal})
        slack = cap*1024-floor
        path_counts = {0:1}
        for layer in layers[:-1]:
            after = defaultdict(int)
            for state in layer:
                for _, nxt in edges[state]:
                    after[nxt] += path_counts[state]
            path_counts = after
        print('GRAPH',len(edges)+1,'PATHS',sum(path_counts.values()),'ROWS',len(maximal),
              'FLOOR',floor/1024,'PEAK',peak,flush=True)
        if slack < 0:
            print('PRICE INFEASIBLE',flush=True)
            return
        if attempt == passes:
            break
        nontrivial = [min(c,peak) for c in caps]
        slots = np.repeat(np.arange(tiers),nontrivial)
        cost = np.asarray(excess,dtype=np.int64)[:, slots]
        memo = {}

        def affordable(depth,state):
            mask = layers[depth][state]
            if mask not in memo:
                matrix = cost[list(bits(mask)),:]
                r,c = linear_sum_assignment(matrix)
                memo[mask] = matrix[r,c].sum() <= slack
            return memo[mask]

        reduced = filter_graph(graph,affordable)
        if reduced is None:
            print('MATCH INFEASIBLE',flush=True)
            return
        print('MATCH PRUNE',len(edges)-len(reduced[1]),'states',sum(not x for x in memo.values()),
              'infeasible rows',flush=True)
        if len(reduced[1]) == len(edges):
            break
        graph = reduced

    model = cp_model.CpModel()
    choices = [{t:model.new_bool_var(f'v{v}_{t}') for t in range(tiers)
                if excess[v][t] <= slack} for v in range(len(window.reads))]
    for ch in choices:
        model.add_exactly_one(ch.values())
    model.add(sum(window.reads[v]*(t+1)*x for v,ch in enumerate(choices)
                  for t,x in ch.items()) <= cap)
    eligible = [sum(1 << v for v,ch in enumerate(choices) if t in ch) for t in range(tiers)]

    def load(mask,t):
        return sum(choices[v][t] for v in bits(mask & eligible[t]))

    penalty = [excess[v][t]*x for v,ch in enumerate(choices) for t,x in ch.items() if excess[v][t]]
    for row,t,capacity,weight in priced:
        used = load(row,t-1)
        penalty.append(weight*(capacity-used))
        model.add(used >= capacity-slack//weight)
    model.add(sum(penalty) <= slack)
    unconditional = set()
    for row in maximal:
        for t,mask in enumerate(eligible):
            here = row & mask
            if here.bit_count() > caps[t] and (t,here) not in unconditional:
                model.add(load(here,t) <= caps[t])
                unconditional.add((t,here))

    flags = [{0:model.new_constant(1)}]
    activated = defaultdict(list)
    for depth, layer in enumerate(layers[1:],1):
        current = {s:model.new_bool_var(f'd{depth}_{s}') for s in layer}
        model.add_exactly_one(current.values())
        for s,x in flags[-1].items():
            model.add_bool_or([~x,*(current[n] for _,n in edges[s])])
        flags.append(current)
        for state,live in layer.items():
            for t,mask in enumerate(eligible):
                here = live & mask
                if here.bit_count() > caps[t] and (t,here) not in unconditional:
                    activated[t,here].append(current[state])
    for (t,here), triggers in activated.items():
        active = triggers[0] if len(triggers)==1 else model.new_bool_var('row used')
        if len(triggers)>1:
            for trigger in triggers:
                model.add_implication(trigger,active)
        model.add(load(here,t) <= caps[t]).only_enforce_if(active)

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 481
    solver.parameters.max_time_in_seconds = seconds
    result = solver.solve(model)
    print(solver.status_name(result),solver.wall_time,'capacity rows',len(activated),flush=True)
    if result not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    chosen = [next(s for s,f in layer.items() if solver.value(f)) for layer in flags]
    order = identity[:lo] + tuple(lo+(x^y).bit_length()-1 for x,y in zip(chosen,chosen[1:])) + identity[hi:]
    cost, exact, ir = allocate(order,8)
    assert ir and exact and cost <= cap
    improvement = b-a-(order.index(b)-order.index(a))
    assert improvement>0
    record = dict(order=order,region=region,target=target,separator=separator(set(region)),
                  score=cost,improvement=improvement,limits=limits,branch=branch)
    (W/f'{name}.json').write_text(json.dumps(record)+'\n')
    (W/f'{name}.ir').write_text(ir)
    print('WITNESS',cost,improvement,[order.index(i) for i in region],flush=True)

def regions(a,b):
    peer, = deps[b]-{a}
    finish = {peer,b}
    if ops[peer].code == 'add':
        finish |= deps[peer]
    for subset in (finish,finish|{a}):
        stages = {s for i in finish if ops[i].code == 'mul' for s in deps[i] if ops[s].code == 'copy'}
        yield subset,stages
        if stages:
            yield subset|stages,stages

def main():
    p = argparse.ArgumentParser()
    p.add_argument('suite',choices=('cal','finish','inward','split'))
    p.add_argument('--seconds',type=float,default=3)
    p.add_argument('--passes',type=int,default=0)
    args = p.parse_args()
    for a,b in ([(74,107)] if args.suite=='cal' else targets):
        for idx,(region,stages) in enumerate(regions(a,b)):
            if (args.suite=='finish' and a in region) or (args.suite=='inward' and a not in region):
                continue
            if args.suite=='cal' and a in region:
                continue
            if args.suite=='split' and (idx!=3 or len(stages)!=2):
                continue
            lo = min(region)
            b_min = max(a+1,lo-14)
            limits = {b:(b_min,b-1)}
            if a in region:
                limits[a] = (a+1,b-2)
            branches = [None]
            if args.suite=='split':
                s,t = sorted(stages)
                branches = [(s,t),(t,s)]
            for branch in branches:
                suffix = '' if not branch else f'-{branch[0]}'
                solve(f'{args.suite}-{a}-{b}-{idx}{suffix}',sorted(region),(a,b),limits,
                      665 if args.suite=='cal' else 664,args.seconds,branch,args.passes)

if __name__=='__main__':
    main()

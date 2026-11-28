"""Choose a ready-operation path for one interleaved panel boundary and color it."""
import argparse
from collections import defaultdict
import sys
from types import SimpleNamespace

from ortools.sat.python import cp_model
import numpy as np
from scipy.optimize import linear_sum_assignment
from panel468 import ROOT, W, base, ea, identity, lines, ops, product, releases

sys.path.insert(0, str(next(ROOT.glob('attempts/attempt_0443*/work'))))
from exchange import build, mandatory_rows, price, universal_cliques
from profile_dp import Window, bits

def filter_graph(graph, allowed):
    """Prune invalid prefixes and unreachable states in both directions."""
    layers, edges = graph
    below = {next(iter(layers[-1]))}
    kept_layers = [layers[-1]]
    kept_edges = {}
    for depth in reversed(range(len(layers)-1)):
        current = {}
        for state, live in layers[depth].items():
            if not allowed(depth, state):
                continue
            transitions = [(i,t) for i,t in edges[state] if t in below]
            if transitions:
                current[state] = live
                kept_edges[state] = transitions
        below = current.keys()
        kept_layers.append(current)
    kept_layers.reverse()
    if 0 not in kept_layers[0]:
        return None
    reachable = {0}
    for depth, layer in enumerate(kept_layers):
        kept_layers[depth] = {s: layer[s] for s in reachable}
        if depth < len(kept_layers)-1:
            reachable = {t for s in reachable for _,t in kept_edges[s]}
        else:
            assert len(reachable) == 1
    return kept_layers, {s: kept_edges[s] for l in kept_layers[:-1] for s in l}

def price_prune(window, graph, tiers, cap):
    """Remove frontiers whose cheapest tier matching exceeds priced slack."""
    n = len(window.reads)
    exterior = set(window.exterior)
    rows = exterior | universal_cliques([window], exterior, n)
    rows |= mandatory_rows(graph, len(window.ops), n)
    maximal = []
    for row in sorted(rows, key=int.bit_count, reverse=True):
        if not any(row & m == row for m in maximal):
            maximal.append(row)
    caps = [2*t-1 for t in range(1,tiers+1)]
    floor, excess, _ = price(window.reads, {row:caps for row in maximal})
    slack = cap*1024-floor
    if slack < 0:
        print('PRICE MATCH FLOOR', floor/1024, flush=True)
        return None
    slots = np.repeat(np.arange(tiers), caps)
    costs = np.asarray(excess, dtype=np.int64)[:, slots]
    memo = {}
    layers, _ = graph

    def affordable(depth, state):
        live = layers[depth][state]
        if live not in memo:
            matrix = costs[list(bits(live)), :]
            row, col = linear_sum_assignment(matrix)
            memo[live] = matrix[row,col].sum() <= slack
        return memo[live]

    filtered = filter_graph(graph, affordable)
    print('PRICE MATCH FLOOR', floor/1024, 'blocked cliques', sum(not ok for ok in memo.values()),
          'states', len(graph[1])+1, 'remaining', len(filtered[1])+1 if filtered else 0, flush=True)
    return filtered

def solve(args):
    lo, hi = args.lo, args.hi
    window = Window(base, lo, hi)
    graph = window.graph(args.nodes, args.before)
    if graph is None:
        print('GRAPH CAPPED')
        return
    ps = tuple(product)
    left, right = [sum(1 << (i-lo) for i in ps[4*p:4*p+4] if lo <= i < hi)
                   for p in (args.panel, args.panel+1)]
    assert left and right
    targets = {}
    for label, reads in lines.items():
        name = ''.join(map(str,label))
        if (not args.target or name in args.target) and lo < reads[-1] < hi:
            mask = sum(1 << (i-lo) for i in reads if i >= lo)
            targets[name] = (reads[-1]-lo, mask)
    assert targets
    fixed = next(iter(targets.values())) if len(targets) == 1 else None

    def allowed(depth, done):
        # If one side completes with the other untouched, the product panels
        # would remain disjoint in the resulting schedule.
        if not args.no_mix and ((done & left == left and not done & right)
                               or (done & right == right and not done & left)):
            return False
        return not fixed or depth != fixed[0] or done & fixed[1] == fixed[1]

    graph = filter_graph(graph, allowed)
    if graph is None:
        print('NO LEGAL PATH')
        return
    layers, edges = graph
    peak = max(ea.extract_liveness_and_cliques(base)[-1],
               max(live.bit_count() for layer in layers for live in layer.values()))
    tiers = (peak + 2) // 2
    for _ in range(getattr(args, 'price_passes', 0)):
        pruned = price_prune(window, graph, tiers, args.cap)
        if pruned is None:
            print('PRICE MATCH INFEASIBLE', flush=True)
            return
        unchanged = len(pruned[1]) == len(graph[1])
        graph = pruned
        if unchanged:
            break
    layers, edges = graph
    settings = SimpleNamespace(cap=args.cap, tiers=tiers, dual=True, radius=169, step=tiers)
    _, address = ea.parse_ir_to_ssa((W/'control.ir').read_text())
    dispatch = [ea.addr_cost(address[v]) for v in range(len(address))]
    path_counts = {0: 1}
    for layer in layers[:-1]:
        after = defaultdict(int)
        for state in layer:
            for _, target in edges[state]:
                after[target] += path_counts[state]
        path_counts = after
    print('STATES', len(edges)+1, 'PATHS', sum(path_counts.values()), 'PEAK', peak,
          'TARGETS', targets, flush=True)
    model, choice = build(settings, base, dispatch, [window], [graph])
    if model is None:
        print('DUAL INFEASIBLE')
        return
    eligible = [sum(1 << v for v,ch in enumerate(choice) if t in ch)
                for t in range(1, tiers+1)]
    flags = [{0: model.new_constant(1)}]
    capacities = defaultdict(list)
    for depth, layer in enumerate(layers[1:], 1):
        flags.append({s: model.new_bool_var(f'd{depth}s{s}') for s in layer})
        model.add_exactly_one(flags[-1].values())
        for state, flag in flags[-2].items():
            model.add_bool_or([flag.negated(), *(flags[-1][t] for _,t in edges[state])])
        for state, live in layer.items():
            for t, mask in enumerate(eligible, 1):
                row = live & mask
                if row.bit_count() > 2*t-1:
                    capacities[t, row].append(flags[-1][state])
    if not fixed:
        model.add_bool_or([flag for depth, mask in targets.values()
                           for s, flag in flags[depth].items() if s & mask == mask])
    for (t,row), triggers in capacities.items():
        # A clique used at any selected prefix must fit this tier.
        if len(triggers) == 1:
            active = triggers[0]
        else:
            active = model.new_bool_var('capacity')
            for trigger in triggers:
                model.add_implication(trigger, active)
        model.add(sum(choice[v][t] for v in bits(row)) <= 2*t-1).only_enforce_if(active)
    for v, ch in enumerate(choice):
        for tier, flag in ch.items():
            model.add_hint(flag, int(tier == dispatch[v]))
    print('CAPACITIES',len(capacities), flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.random_seed = 468
    solver.parameters.num_search_workers = args.workers
    solver.parameters.max_time_in_seconds = args.seconds
    result = solver.solve(model)
    print('STATUS', solver.status_name(result), 'WALL', solver.wall_time, flush=True)
    if result not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return
    idx = []
    past = 0
    for layer in flags[1:]:
        state = next(s for s, flag in layer.items() if solver.value(flag))
        idx.append((state ^ past).bit_length()-1)
        past = state
    order = identity[:lo] + tuple(lo+i for i in idx) + identity[hi:]
    early = releases(order)
    assert any(''.join(map(str,t)) in targets for t,_,_ in early)
    pg = window.reorder(idx)
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    selected = [next(t for t, b in ch.items() if solver.value(b)) for ch in choice]
    tier_ordered = selected[:32] + [selected[ops[i].dest] for i in order]
    phys = ea.color_tiers_fast(n, birth, end, reads, tier_ordered)
    ir = ea.emit_ir_from_ssa(pg, phys)
    score = ea.verify_and_score_ir(ir)
    assert score <= args.cap
    (W/f'{args.name}.ir').write_text(ir)
    (W/f'{args.name}.order').write_text(' '.join(map(str, order))+'\n')
    print('WITNESS', score, early, 'window order', order[lo:hi], flush=True)

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('name')
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    p.add_argument('panel',type=int)
    p.add_argument('--target',nargs='+')
    p.add_argument('--before',type=lambda s:tuple(map(int,s.split(':'))),nargs='*',default=[])
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--seconds',type=int,default=12)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--nodes',type=int,default=12000)
    p.add_argument('--price-passes',type=int,default=0)
    p.add_argument('--no-mix',action='store_true')
    solve(p.parse_args())

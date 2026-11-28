"""Match the actual product endpoints of a fixed histogram, then check GF(2) ranks."""
import argparse
from ast import literal_eval
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import time
from ortools.sat.python import cp_model

def bit_rank(rows):
    pivots = {}
    for value in rows:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)

def check_graph(edges, vertices):
    ranks = []
    forbidden = []
    for f in range(1, 16):
        rows = [0] * vertices
        adj = defaultdict(list)
        for eid, (u, v, tag) in edges:
            if (tag & f).bit_count() % 2:
                rows[u] ^= 1 << v
                rows[v] ^= 1 << u
                adj[u].append((v, eid))
                adj[v].append((u, eid))
        rank = bit_rank(rows)
        ranks.append(rank)
        if rank >= 32:
            continue
        # In a graph of maximum degree two, an even cycle loses two ranks.
        # Equal parallel edges form a two-cycle with the same rank loss.
        seen = set()
        for start in adj:
            if start in seen:
                continue
            nodes, component = [], set()
            stack = [start]
            while stack:
                u = stack.pop()
                if u in seen:
                    continue
                seen.add(u)
                nodes.append(u)
                for v, eid in adj[u]:
                    component.add(eid)
                    if v not in seen:
                        stack.append(v)
            if len(component) == len(nodes) and len(nodes) % 2 == 0:
                forbidden.append(tuple(sorted(component)))
    return ranks, forbidden

def solve(hist, budget, seed):
    labels = [[int(tag)] for tag, count in hist['leaf'].items() for _ in range(count)]
    labels += [list(literal_eval(tags)) for tags,count in hist['joint'].items() for _ in range(count)]
    assert len(labels) == hist['D'] and sum(map(len, labels)) == 2 * hist['P']
    assert all(len(tags) == len(set(tags)) for tags in labels)
    by_tag = defaultdict(list)
    for u, tags in enumerate(labels):
        for tag in tags:
            by_tag[tag].append(u)
    edges = [(u, v, tag) for tag, endpoints in by_tag.items() for u, v in combinations(endpoints, 2)]
    model = cp_model.CpModel()
    chosen = [model.new_bool_var(f'e{i}') for i in range(len(edges))]
    for tag, endpoints in by_tag.items():
        for u in endpoints:
            model.add_exactly_one(chosen[i] for i, (a,b,t) in enumerate(edges) if t==tag and u in (a,b))
    for f in range(1,16):
        match = {}
        for i, (u,v,t) in enumerate(edges):
            if (f&t).bit_count()%2:
                match[i] = model.new_bool_var(f'm{f}_{i}')
                model.add(match[i] <= chosen[i])
        for u in range(len(labels)):
            model.add_at_most_one(x for i,x in match.items() if u in edges[i][:2])
        model.add(sum(match.values()) >= 16)

    start = time.monotonic()
    tried, cuts = 0, set()
    result = dict(vertices=labels, seed=seed)
    while (left := budget - (time.monotonic()-start)) > 0:
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = 1
        solver.parameters.random_seed = seed
        solver.parameters.max_time_in_seconds = left
        status = solver.solve(model)
        result['status'] = solver.status_name(status)
        if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
            break
        graph = [(i,edge) for i,edge in enumerate(edges) if solver.value(chosen[i])]
        ranks, failed = check_graph(graph, len(labels))
        tried += 1
        result['ranks'] = ranks
        if min(ranks) >= 32:
            result['edges'] = [edge for i,edge in graph]
            result['status'] = 'WITNESS'
            break
        new = set(failed) - cuts
        assert new, (ranks, failed)
        for bad in sorted(new):
            model.add(sum(chosen[i] for i in bad) < len(bad))
        cuts.update(new)
    result.update(solutions_checked=tried, even_cycle_cuts=len(cuts), seconds=time.monotonic()-start)
    return result

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--seconds',type=float,default=55)
    p.add_argument('--seed',type=int,default=153)
    opt=p.parse_args()
    data=solve(json.loads(opt.input.read_text()),opt.seconds,opt.seed)
    opt.output.write_text(json.dumps(data,indent=2)+'\n')
    print({k:v for k,v in data.items() if k not in ('edges','vertices')})

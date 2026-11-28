"""Retiming and edge replacement with mandatory product spills from fixed linear reads."""
from collections import defaultdict
import json
from pathlib import Path

from ortools.sat.python import cp_model

from anchor_probe import SLOTS


def solve(path, keep_edges, product_intervals, reserve_high=False):
    data = json.loads(path.read_text())
    ops = data['ops']
    clean = {1 << (a - 1) for a in data['clean']}
    mem = {a: 1 << (a - 1) for a in range(1, 33)}
    states = [mem.copy()]
    for op, dst, *src in ops:
        if op == 'cancel':
            value = 1 << (32 + src[0])
        else:
            value = mem[src[0]]
            if op == 'add':
                value ^= mem[src[1]]
        mem[dst] = value
        states.append(mem.copy())

    feeds = set()
    blocked = set()
    mandatory_linear = {}
    mandatory9 = {}
    feeds9 = set()
    for stage in reversed(range(len(states))):
        if stage < len(ops) and ops[stage][0] != 'cancel':
            feeds.update(states[stage][a] for a in ops[stage][2:] if a in SLOTS)
            feeds9.update(states[stage][a] for a in ops[stage][2:] if a <= 9)
        mandatory_linear[stage] = feeds.copy()
        mandatory9[stage] = feeds9.copy()
        if all(states[stage][a] in feeds for a in SLOTS):
            blocked.add(stage)

    ever = {t: {m[a] for m in states for a in range(1, t+1)} for t in (4, 9)}
    fixed = {tuple(sorted((states[at][a], states[at][b])))
             for at, a, b in data['products']}
    c, _, _, _, m4, q4, _, products, _, _, r9, *_ = data['row']
    if reserve_high and q4 <= 2 and data['row'][9] == 12:
        q4 -= 1
    model = cp_model.CpModel()
    by_edge = defaultdict(list)
    slow4, slow9, spills = [], [], []
    by_stage = defaultdict(list)
    uses_at = defaultdict(list)
    uses9 = defaultdict(list)
    for t, m in enumerate(states):
        cheapest = {v: a for a, v in sorted(m.items(), reverse=True)}
        allowed = sorted(v for v, a in cheapest.items()
                         if all(v not in ever[tier] or a <= tier for tier in ever))
        for i, u in enumerate(allowed):
            for v in allowed[i+1:]:
                if keep_edges and (u, v) not in fixed:
                    continue
                x = model.new_bool_var(f'e{u}_{v}_t{t}')
                slow4.append(sum(cheapest[w] > 4 for w in (u, v)) * x)
                slow9.append(sum(cheapest[w] > 9 for w in (u, v)) * x)
                if not product_intervals and t in blocked:
                    spills.append(x)
                by_edge[u, v].append(x)
                by_stage[t].append(x)
                for w in (u, v):
                    if cheapest[w] <= 9:
                        uses9[t, w].append(x)
                    if cheapest[w] <= 4:
                        uses_at[t, w].append(x)
    by_direction = defaultdict(list)
    edges = []
    for (u, v), positions in by_edge.items():
        edge = model.new_bool_var(f'pair{u}_{v}')
        model.add(sum(positions) == edge)
        edges.append(edge)
        by_direction[u].append(edge)
        by_direction[v].append(edge)
    used = []
    for v, incident in by_direction.items():
        active = model.new_bool_var(f'used{v}')
        degree = sum(incident)
        cap = 1 if v not in ever[4] else 3
        if v in clean:
            model.add(degree >= 4)
            cap = 8
        model.add(degree <= cap * active)
        model.add(degree >= active)
        used.append(active)
    model.add(sum(used) == data['distinct'])
    model.add(sum(edges) == products)
    model.add(sum(slow4) == m4)
    model.add(sum(slow9) <= r9 + c - 31)
    if product_intervals:
        for t, candidates in by_stage.items():
            # Until the first direction is released, every product spills.
            # A direction with no later use releases at its last incident product.
            charged = model.new_int_var(0, q4, f'spill_at{t}')
            spill_all = model.new_bool_var(f'all_spill{t}')
            model.add(charged >= sum(candidates)).only_enforce_if(spill_all)
            choices = [spill_all]
            for address in SLOTS:
                w = states[t][address]
                if w in mandatory_linear[t]:
                    continue
                release = model.new_bool_var(f'release{t}_{address}')
                future = [x for at in range(t + 1, len(states)) for x in uses_at[at, w]]
                if future:
                    model.add(sum(future) == 0).only_enforce_if(release)
                model.add(charged >= sum(uses_at[t, w]) - 1).only_enforce_if(release)
                choices.append(release)
            model.add_exactly_one(choices)
            spills.append(charged)
    strict9 = data['row'][7] == 38 and data['distinct'] == 46
    if strict9:
        # The archived lift has six slow multiply reads, a full tier and
        # one slow quadratic read. All nine-cell product destinations
        # must be cheap and no direction can leave and return.
        model.add(sum(slow9) == 6)
        for t, candidates in by_stage.items():
            none = model.new_bool_var(f'no_products_{t}')
            model.add(sum(candidates) == 0).only_enforce_if(none)
            choices = [none]
            for address in range(1, 10):
                w = states[t][address]
                if w in mandatory9[t]:
                    continue
                release = model.new_bool_var(f'release9_{t}_{address}')
                future = [x for at in range(t + 1, len(states)) for x in uses9[at, w]]
                if future:
                    model.add(sum(future) == 0).only_enforce_if(release)
                model.add(sum(uses9[t, w]) <= 1).only_enforce_if(release)
                choices.append(release)
            model.add_exactly_one(choices)
    model.add(sum(spills) <= q4)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 20
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    print(path.stem, 'fixed edges' if keep_edges else 'free edges',
          'all intervals' if product_intervals else 'linear only',
          'with high-rank reserve' if reserve_high else 'raw budget',
          solver.status_name(status), 'blocked stages', sorted(blocked),
          'spill count', solver.value(sum(spills)) if status in
          (cp_model.OPTIMAL, cp_model.FEASIBLE) else '-', flush=True)


if __name__ == '__main__':
    import sys
    for path in map(Path, sys.argv[1:]):
        solve(path, False, True, reserve_high=True)

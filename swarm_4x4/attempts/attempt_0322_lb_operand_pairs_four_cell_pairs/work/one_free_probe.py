"""Retiming and edge replacement with mandatory product spills from fixed linear reads."""
from collections import defaultdict
import argparse
import json
from pathlib import Path

from ortools.sat.python import cp_model

SLOTS = range(1, 5)


def solve(path, keep_edges, product_intervals, reserve_high=False, one_free=False, parallel=False, early_spill=False, seconds=12):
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
    for stage in reversed(range(len(states))):
        if stage < len(ops) and ops[stage][0] != 'cancel':
            feeds.update(states[stage][a] for a in ops[stage][2:] if a in SLOTS)
        mandatory_linear[stage] = feeds.copy()
        if all(states[stage][a] in feeds for a in SLOTS):
            blocked.add(stage)

    ever = {t: {m[a] for m in states for a in range(1, t+1)} for t in (4, 9)}
    fixed = {tuple(sorted((states[at][a], states[at][b])))
             for at, a, b in data['products']}
    c, _, _, _, m4, q4, _, products, _, _, r9, *_ = data['row']
    import_budget = q4
    if reserve_high and data["row"][9] == 12 and q4 <= 2:
        q4 -= 1
        import_budget -= 1
    model = cp_model.CpModel()
    by_edge = defaultdict(list)
    slow4, slow9, spills = [], [], []
    high = {16: [], 25: []}
    by_stage = defaultdict(list)
    uses_at = defaultdict(list)
    for t, m in enumerate(states):
        cheapest = {v: a for a, v in sorted(m.items(), reverse=True)}
        allowed = sorted(v for v, a in cheapest.items()
                         if all(v not in ever[tier] or a <= tier for tier in ever))
        for i, u in enumerate(allowed):
            for v in allowed[i+1:]:
                if keep_edges and (u, v) not in fixed:
                    continue
                x = model.new_int_var(0, 3 if parallel else 1, f'e{u}_{v}_t{t}')
                slow4.append(sum(cheapest[w] > 4 for w in (u, v)) * x)
                slow9.append(sum(cheapest[w] > 9 for w in (u, v)) * x)
                for tier, costs in high.items():
                    costs.append(sum(cheapest[w] > tier for w in (u, v)) * x)
                if not product_intervals and t in blocked:
                    spills.append(x)
                by_edge[u, v].append(x)
                by_stage[t].append(x)
                for w in (u, v):
                    if cheapest[w] <= 4:
                        uses_at[t, w].append(x)
    by_direction = defaultdict(list)
    edges = []
    for (u, v), positions in by_edge.items():
        edge = model.new_int_var(0, 3 if parallel else 1, f'pair{u}_{v}')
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
    imports = []
    stage_bills = {}
    if product_intervals:
        for t, candidates in by_stage.items():
            # Until the first direction is released, every product spills.
            # A direction with no later use releases at its last incident product.
            charged = model.new_int_var(0, q4, f'spill_at{t}')
            stage_bills[t] = charged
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
            if one_free:
                persistent = []
                for w in {states[t][a] for a in SLOTS}:
                    if w in mandatory_linear[t]:
                        persistent.append(1)
                        continue
                    future = [x for at in range(t + 1, len(states))
                              for x in uses_at[at, w]]
                    if future:
                        held = model.new_bool_var(f'held{t}_{w}')
                        model.add(sum(future) >= 1).only_enforce_if(held)
                        model.add(sum(future) == 0).only_enforce_if(held.Not())
                        persistent.append(held)
                three = model.new_bool_var(f'three_persistent{t}')
                model.add(sum(persistent) >= 3).only_enforce_if(three)
                model.add(sum(persistent) <= 2).only_enforce_if(three.Not())
                stage_imports = model.new_int_var(0, import_budget, f'imports{t}')
                imports.append(stage_imports)
                # One cheap low-rank value can survive at the next stage
                # boundary. Each earlier birth needs its own deferred low
                # read, or an above-tier quadratic import during this stage
                # to combine with the one cheap quadratic value.
                model.add(charged + stage_imports >= sum(candidates) - 1).only_enforce_if(three)
            spills.append(charged)
    if early_spill:
        for tier, costs in high.items():
            linear_cost = sum(a > tier for op, _, *src in ops if op != 'cancel' for a in src)
            cap = data['row'][11 if tier == 16 else 12]
            # Before the first linear write, all 32 independent originals
            # still need a linear representation. Each product must start
            # outside those cells and needs its own subsequent high read.
            model.add(sum(costs) + sum(by_stage[0]) + linear_cost <= cap)
    model.add(sum(spills) <= q4)
    model.add(sum(imports) <= import_budget)
    model.minimize(sum(spills))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 322
    status = solver.solve(model)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        by_variable = {x.index: (u, v) for (u, v), positions in by_edge.items() for x in positions}
        trace = [
            {'stage': t, 'pairs': [by_variable[x.index] for x in candidates
                                   for _ in range(solver.value(x))],
             'billed_spills': solver.value(stage_bills[t])}
            for t, candidates in by_stage.items()
            if any(solver.value(x) for x in candidates)
        ]
        witness = Path('work') / f'{path.stem}-occupancy-{"parallel" if parallel else "simple"}.json'
        if early_spill:
            witness = witness.with_stem(witness.stem + '-early')
        if one_free:
            witness.write_text(json.dumps(trace, indent=2) + '\n')
    print(path.stem, 'fixed edges' if keep_edges else 'free edges',
          'all intervals' if product_intervals else 'linear only',
          'with high-rank reserve' if reserve_high else 'raw budget',
          solver.status_name(status), 'blocked stages', sorted(blocked),
          'one-free', one_free, 'early-spill', early_spill, 'spill count', solver.value(sum(spills)) if status in
          (cp_model.OPTIMAL, cp_model.FEASIBLE) else '-', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--parallel', action='store_true')
    parser.add_argument('--base', action='store_true')
    parser.add_argument('--early-spill', action='store_true')
    parser.add_argument('--anchor', type=int)
    parser.add_argument('--seconds', type=int, default=12)
    args = parser.parse_args()
    for path in sorted(Path('../..').glob('attempts/attempt_0227*/work/anchor-*.json')):
        if args.anchor and path.stem != f'anchor-{args.anchor}':
            continue
        solve(path, False, True, reserve_high=True, one_free=not args.base, parallel=args.parallel, early_spill=args.early_spill, seconds=args.seconds)

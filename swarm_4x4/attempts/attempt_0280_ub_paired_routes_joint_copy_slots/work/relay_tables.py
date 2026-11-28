"""Constrain a distinguished two-hop path in the tight replica flow of attempt 268."""
import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

import numpy as np
from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent.parent / 'attempt_0185_ub_paired_routes_joint_copy_slots' / 'work'
sys.path.insert(0, str(PRIOR))
from replica_flow import CAPACITY, RootGraph, Trace, address_bit, bits, emit, fixed_schedule, tier, timeline


def finite_var(model, values, name):
    values = sorted(set(values))
    if len(values) == 1:
        return values[0]
    return model.new_int_var_from_domain(cp_model.Domain.from_values(values), name)


def table(model, columns, rows):
    variable_columns = [i for i, col in enumerate(columns) if not isinstance(col, int)]
    if variable_columns:
        model.add_allowed_assignments(
            [columns[i] for i in variable_columns],
            sorted({tuple(row[i] for i in variable_columns) for row in rows}),
        )


def useful_cuts(model, root, trace, events, layers, masks):
    """Mark each live tier that will serve arithmetic before its current replica dies."""
    future = {}
    result = {}
    for t, edges in reversed(layers):
        states = {after for _, after, _ in edges}
        event = events[t]
        reads_root = (event.kind == 'pre' and event.op.name != 'exit'
                      and any(trace.root[v] == root for v in event.op.src))
        now = {}
        for bit in set().union(*(set(bits(state)) for state in states)):
            carry = future.get(bit, 0)
            carry_values = [carry] if isinstance(carry, int) else [0, 1]
            rows = [
                (state, later, int(bool(state & bit) and
                                   (later or (reads_root and state & -state == bit))))
                for state in states for later in carry_values
            ]
            hit = finite_var(model, [row[2] for row in rows], f'arithmetic_use_{root}_{t}_{bit}')
            table(model, [masks[t], carry, hit], rows)
            now[bit] = hit
        future = now
        if event.kind != 'pre' or event.op.name == 'exit':
            continue
        guaranteed = sum(v for v in now.values() if isinstance(v, int))
        modal = [v for v in now.values() if not isinstance(v, int)]
        if guaranteed >= 2:
            result[t] = 1
        elif guaranteed + len(modal) >= 2:
            fork = model.new_bool_var(f'useful_{root}_{t}')
            model.add(sum(modal) >= 2 - guaranteed).only_enforce_if(fork)
            model.add(sum(modal) < 2 - guaranteed).only_enforce_if(~fork)
            result[t] = fork
    return result


def solve(args):
    trace = Trace(args.source)
    frozen = Trace(args.control)
    assert trace.signature() == frozen.signature()
    relay_root = args.relay_root
    released = set(args.roots)
    assert relay_root in released and relay_root < 32
    relay_hops = []
    has_copy = {trace.root[op.dst] for group in trace.gaps for op in group}
    variable = released | (set(trace.roots) - has_copy if args.recolor else set())
    raw = json.loads(Path(args.dual).read_text())
    gap_slots = raw['gap_caps'] if args.safe_slots else [args.slots] * len(trace.gaps)
    events = timeline(trace, released, gap_slots)
    usage, _ = fixed_schedule(trace, events, variable)
    prices = np.zeros((2 * len(trace.arithmetic) + 2, 7), dtype=np.int64)
    for cut, band, charge in raw['prices']:
        prices[cut, band - 1] = charge
    occupancy = np.array([[int(bool(mask & bit)) for bit in CAPACITY] for mask in range(128)])
    price = prices @ occupancy.T
    allowed = raw['allowed']
    budgets = {int(r): value for r, value in raw['budgets'].items()}
    scale = raw['cost_scale']
    assert sum(budgets.values()) - int((prices * np.arange(1, 14, 2)).sum()) == 665 * scale
    model = cp_model.CpModel()
    residents = defaultdict(list)
    copies = defaultdict(list)
    charge_terms = []
    routes = {}
    envelopes = defaultdict(list)
    overlap_terms = []
    useful_at = defaultdict(list)
    for root in sorted(variable):
        permitted = {}
        for event in events:
            if event.cut is not None:
                good = np.zeros(128, dtype=bool)
                good[allowed.get(f'{root},{event.cut}', [])] = True
                permitted[event.cut] = good
        width = args.width if root in released and root != relay_root else 1
        graph = RootGraph(root, width, root in released, trace,
                          events, price, budgets[root], scale, permitted, True)
        if not graph.layers:
            print(f'Root {root} has no tight width-{width} route (minimum {graph.minimum}, budget {budgets[root]})', flush=True)
            return
        layers = sorted(graph.layers.items())
        if root == relay_root:
            if args.descending:
                layers = [(t, [e for e in edges if not e[2] or e[2]<e[0]]) for t,edges in layers]
            if not any(c for _,edges in layers for _,_,c in edges):
                print('No eligible tight copy on target root',root,flush=True)
                return
        masks = {}
        for t, edges in layers:
            masks[t] = finite_var(model, [b for _, b, _ in edges], f'm_{root}_{t}')
        for t, edges in layers:
            before = masks.get(t - 1, 0)
            after = masks[t]
            new = finite_var(model, [c for _, _, c in edges], f'd_{root}_{t}')
            rows = {(a, b, c, tier(a & -a) if c else 0) for a, b, c in edges}
            cost = finite_var(model, [row[3] for row in rows], f'p_{root}_{t}')
            table(model, [before, after, new, cost], rows)
            routes[root, t] = before, after, new
            if root == relay_root:
                if isinstance(new, int):
                    if new:
                        relay_hops.append((t,1))
                else:
                    copied = model.new_bool_var(f'relay_hop_{t}')
                    model.add(new > 0).only_enforce_if(copied)
                    model.add(new == 0).only_enforce_if(~copied)
                    relay_hops.append((t,copied))
            if isinstance(cost, int):
                if cost:
                    charge_terms.append(cost)
                    copies[t].append(1)
            else:
                charge_terms.append(cost)
                active = model.new_bool_var(f'copy_{root}_{t}')
                model.add(cost > 0).only_enforce_if(active)
                model.add(cost == 0).only_enforce_if(~active)
                copies[t].append(active)

            masks_here = {b for _, b, _ in edges}
            mandatory = set(CAPACITY).intersection(*(set(bits(b)) for b in masks_here))
            optional = set().union(*(set(bits(b)) for b in masks_here)) - mandatory
            mandatory_sum = sum(mandatory)
            for bit in mandatory:
                residents[t, bit].append(1)
            terms = []
            for bit in sorted(optional):
                lit = model.new_bool_var(f'live_{root}_{t}_{bit}')
                residents[t, bit].append(lit)
                terms.append(bit * lit)
            if terms:
                model.add(after == mandatory_sum + sum(terms))
            if root in released and events[t].kind == 'pre':
                sizes = [(b, int(b.bit_count() > 1)) for b in masks_here]
                overlap = finite_var(model, [b for _, b in sizes], f'overlap_{root}_{t}')
                table(model, [after, overlap], sizes)
                overlap_terms.append(overlap)
                if not args.useful:
                    envelopes[root].append(overlap)
        if root == relay_root:
            model.add(sum(x for _,x in relay_hops) == 2)
            if not args.descending:
                first, last = masks[min(masks)],masks[max(masks)]
                model.add(first != last)
            read_times = [t for t,_ in layers if events[t].kind == 'pre' and
                          any(trace.root[v] == root for v in events[t].op.src)]
            assert len(read_times) == 4
            stages = [model.new_int_var(0,2,f'read_stage_{i}') for i in range(4)]
            for read,stage in zip(read_times,stages):
                model.add(stage == sum(x for t,x in relay_hops if t<read))
            model.add_allowed_assignments(stages,
                [(0,1,2,2)] if args.original else [(0,1,2,2),(1,1,2,2),(1,2,2,2)])
        if root in released and args.useful:
            useful = useful_cuts(model, root, trace, events, layers, masks)
            envelopes[root] = list(useful.values())
            for t, active in useful.items():
                useful_at[t].append(active)
    for t, event in enumerate(events):
        for bit, cap in CAPACITY.items():
            count = usage[t][bit] + sum(residents[t, bit])
            if event.cut is not None and prices[event.cut, tier(bit) - 1] > 0:
                model.add(count == cap)
            else:
                model.add(count <= cap)
        model.add(sum(copies[t]) <= 1)

    fixed_copy = [e.op for e in events if e.kind == 'fixed']
    copy_count = len(fixed_copy) + sum(c for group in copies.values() for c in group)
    copy_charge = sum(tier(address_bit(trace.address[op.src[0]])) for op in fixed_copy) + sum(charge_terms)
    overlap = sum(overlap_terms)
    joint_cuts = []
    for t, terms in sorted(useful_at.items()):
        if len(terms) < 2:
            continue
        joint = model.new_bool_var(f'joint_{t}')
        model.add(sum(terms) >= 2).only_enforce_if(joint)
        model.add(sum(terms) <= 1).only_enforce_if(~joint)
        joint_cuts.append(joint)
    if args.copy_cap is not None:
        model.add(copy_count <= args.copy_cap)
    if args.min_joint:
        model.add(sum(joint_cuts) >= args.min_joint)
    if args.min_useful_roots:
        fork_roots = []
        for root, terms in sorted(envelopes.items()):
            if terms:
                used = model.new_bool_var(f'has_useful_cut_{root}')
                model.add_max_equality(used, terms)
                fork_roots.append(used)
        model.add(sum(fork_roots) >= args.min_useful_roots)
    for root in args.require:
        model.add(sum(envelopes[root]) >= 1)
    if args.objective == 'charge':
        model.minimize((len(events) + 1) * copy_charge + copy_count)
    elif args.objective == 'overlap':
        model.maximize((len(events) + 1) * overlap - copy_count)
    elif args.objective == 'joint':
        model.maximize((len(events) + 1) * sum(joint_cuts) - copy_count)
    else:
        model.minimize(copy_count)
    solver = cp_model.CpSolver()
    solver.parameters.random_seed = 280
    solver.parameters.num_search_workers = args.workers
    solver.parameters.max_time_in_seconds = args.seconds
    print(f'{len(events)} events, {len(released)} released roots, '
          f'{len(variable)} variable roots, {len(model.proto.variables)} variables', flush=True)
    status = solver.solve(model)
    print(solver.status_name(status), 'objective', solver.objective_value,
          'bound', solver.best_objective_bound, 'seconds', solver.wall_time, flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = {key: tuple(solver.value(x) for x in edge) for key, edge in routes.items()}
        reads, forks, count = emit(trace, events, chosen, variable, args.output, 2)
        assert sum(reads.values()) == 665
        selected_hops = [t for t,active in relay_hops if solver.value(active)]
        print('relay root',relay_root,'slot/tier states',[(t,chosen[relay_root,t]) for t in selected_hops],flush=True)
        assert count == solver.value(copy_count)
        assert reads['copy'] == solver.value(copy_charge)
        assert len(forks) >= args.min_useful_roots
        if args.useful:
            assert set(args.require) <= set(forks)
        print(f'Emitted {args.output} score {sum(reads.values())}, copies {count}, '
              f'forks {forks}, overlap cuts {solver.value(overlap)}, costs {dict(reads)}', flush=True)
        if args.useful:
            certified = {t: sum(solver.value(x) for x in xs) for t, xs in useful_at.items()}
            print('Useful overlap cuts', sum(certified.values()), 'joint cuts',
                  [(events[t].cut // 2, roots) for t, roots in sorted(certified.items()) if roots >= 2],
                  flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', default='work/control.ir')
    parser.add_argument('--control', default='work/control.ir')
    parser.add_argument('--dual', default='work/dual.json')
    parser.add_argument('--output', required=True)
    parser.add_argument('--roots', type=int, nargs='+', default=[7, 11, 15, 30])
    parser.add_argument('--relay-root', type=int, required=True)
    parser.add_argument('--descending', action='store_true')
    parser.add_argument('--original', action='store_true')
    parser.add_argument('--require', type=int, nargs='*', default=[])
    parser.add_argument('--slots', type=int, default=2)
    parser.add_argument('--width', type=int, default=2)
    parser.add_argument('--seconds', type=float, default=15)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--copy-cap', type=int)
    parser.add_argument('--recolor', action='store_true')
    parser.add_argument('--safe-slots', action='store_true')
    parser.add_argument('--useful', action='store_true')
    parser.add_argument('--min-joint', type=int, default=0)
    parser.add_argument('--min-useful-roots', type=int, default=0)
    parser.add_argument('--objective', choices=['charge', 'overlap', 'count', 'joint'], default='charge')
    args = parser.parse_args()
    args.useful |= args.min_joint > 0 or args.min_useful_roots > 0 or args.objective == 'joint'
    solve(args)


if __name__ == '__main__':
    main()

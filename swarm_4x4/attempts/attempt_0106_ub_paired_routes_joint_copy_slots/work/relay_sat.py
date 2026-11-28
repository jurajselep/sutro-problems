"""Two-hop source constraints on attempt 94’s exact interval model."""
import argparse
import json
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model

STRIDE = 16
TIERS = range(1, 8)


def parse(path):
    lines = Path(path).read_text().splitlines()
    inputs = list(map(int, lines[0].split(',')))
    addr = dict(enumerate(inputs))
    birth = dict.fromkeys(addr, 0)
    root = {v: v for v in addr}
    mem = {a: v for v, a in addr.items()}
    arithmetic, copies, reads = [], [], []
    gap, slot = 0, 0
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *src = map(int, args.split(','))
        src = tuple(mem[a] for a in src)
        v = len(addr)
        addr[v] = dst
        mem[dst] = v
        if op == 'copy':
            slot += 1
            time = gap * STRIDE + 2 * slot
            assert 2 * slot < STRIDE
            root[v] = root[src[0]]
            copies.append((time, op, v, src))
        else:
            gap += 1
            slot = 0
            time = gap * STRIDE
            root[v] = v
            arithmetic.append((time, op, v, src))
        birth[v] = time
        reads.extend((time, s) for s in src)
    exit_time = (gap + 1) * STRIDE
    outputs = tuple(mem[int(a)] for a in lines[-1].split(','))
    reads.extend((exit_time, v) for v in outputs)
    ends = dict(birth)
    for t, v in reads:
        ends[v] = max(ends[v], t)
    return addr, birth, root, arithmetic, copies, exit_time, outputs, reads, ends


def tier(a):
    return isqrt(a - 1) + 1


def signature(data):
    _, _, root, arithmetic, _, _, outputs, _, _ = data
    normalized = {v: v for v in range(32)}
    for i, (_, _, v, _) in enumerate(arithmetic, start=32):
        normalized[v] = i
    return (tuple((op, tuple(normalized[root[s]] for s in src))
                  for _, op, _, src in arithmetic),
            tuple(normalized[root[v]] for v in outputs))


def solve(args, data):
    addr, old_birth, root_of, arithmetic, copies, exit_time, outputs, reads, old_end = data
    selected = set(args.roots)
    assert all(root_of[r] == r for r in selected)
    model = cp_model.CpModel()
    by_root = defaultdict(list)
    for time, _, v, _ in copies:
        by_root[root_of[v]].append(v)
    copy_sources = {v: src[0] for _, _, v, src in copies}
    fixed_ops = [e for e in copies if root_of[e[2]] not in selected]
    reserved = {e[0] for e in arithmetic + fixed_ops}
    if args.slots_per_run is not None:
        incumbent_slots = {time for time, _, v, _ in copies if root_of[v] in selected}
        position = 0
        for t in range(1, exit_time):
            if t in reserved:
                position = 0
            else:
                position += 1
                if position > args.slots_per_run and t not in incumbent_slots:
                    reserved.add(t)
    tier_vars, birth, end, active = {}, {}, {}, {}
    replica_vars = []
    family = dict(root_of)
    objective = []
    root_costs = defaultdict(list)
    hints = {}

    def intvar(low, high, name, hint):
        v = model.new_int_var(low, high, name)
        hints[v.index] = (v, hint)
        return v

    def boolean(name, hint):
        return intvar(0, 1, name, int(hint))

    def hint_t(v):
        return tier(addr[v]) if v in addr else 1

    for v, a in addr.items():
        if v in copy_sources and root_of[v] in selected:
            continue
        birth[v] = old_birth[v]
        end[v] = old_end[v]
        if v in selected:
            end[v] = intvar(old_birth[v] + 1, exit_time, f'end_{v}', old_end[v])
        elif root_of[v] not in selected and args.freeze:
            tier_vars[v] = tier(a)

    for r in sorted(selected):
        existing = by_root[r][:]
        uses = [t for t, v in reads if root_of[v] == r]
        earliest = old_birth[r] + 1
        latest = max(uses) - 1
        if args.window is not None and existing:
            radius = args.window * STRIDE
            earliest = max(earliest, old_birth[existing[0]] - radius)
            latest = min(latest, old_birth[existing[-1]] + radius)
        slots = [t for t in range(earliest, latest + 1) if t not in reserved]
        count = 2 if r in args.chain else len(existing) + args.extra
        assert len(existing) <= count or r not in args.chain
        for index in range(count):
            v = existing[index] if index < len(existing) else len(addr) + 100 * r + index
            replica_vars.append(v)
            family[v] = r
            if index >= len(existing):
                by_root[r].append(v)
            active[v] = boolean(f'active_{v}', v in addr)
            if args.keep and v in addr:
                model.add(active[v] == 1)
            dummy = exit_time + len(replica_vars)
            b = model.new_int_var_from_domain(
                cp_model.Domain.from_values(slots + [dummy]), f'birth_{v}')
            hints[b.index] = b, old_birth.get(v, dummy)
            birth[v] = b
            model.add(b != dummy).only_enforce_if(active[v])
            model.add(b == dummy).only_enforce_if(active[v].Not())
            end[v] = intvar(earliest, dummy, f'end_{v}', old_end.get(v, dummy))
            model.add(end[v] > b).only_enforce_if(active[v])
            model.add(end[v] == b).only_enforce_if(active[v].Not())
            if index:
                prev = by_root[r][index - 1]
                model.add(b > birth[prev])
                model.add(active[v] <= active[prev])
    if replica_vars:
        model.add_all_different([birth[v] for v in replica_vars])

    # Lifetime intervals end at the read event. A write can reuse a dying address.
    intervals = defaultdict(list)
    tier_choices = {}
    for v, start in birth.items():
        if v in tier_vars:
            intervals[tier_vars[v]].append(
                model.new_fixed_size_interval_var(start, end[v] - start, f'fixed_{v}'))
            continue
        exists = active.get(v)
        choices = [boolean(f'tier_{v}_{t}', t == hint_t(v) and (v in addr))
                   for t in TIERS]
        tier_choices[v] = choices
        model.add(sum(choices) == (1 if exists is None else exists))
        tier_vars[v] = intvar(0 if exists is not None else 1, 7, f'tier_{v}',
                              hint_t(v) if v in addr else 0)
        model.add(tier_vars[v] == sum(t * b for t, b in zip(TIERS, choices)))
        if isinstance(start, int) and isinstance(end[v], int):
            for t, b in zip(TIERS, choices):
                intervals[t].append(model.new_optional_fixed_size_interval_var(
                    start, end[v] - start, b, f'life_{v}_{t}'))
        else:
            length = intvar(0, exit_time, f'length_{v}',
                            old_end[v] - old_birth[v] if v in addr else 0)
            model.add(length == end[v] - start)
            for t, b in zip(TIERS, choices):
                intervals[t].append(model.new_optional_interval_var(
                    start, length, end[v], b, f'life_{v}_{t}'))
    for t in TIERS:
        model.add_cumulative(intervals[t], [1] * len(intervals[t]), 2*t - 1)

    chosen_ends = defaultdict(list)

    def charge(r, cost):
        objective.append(cost)
        root_costs[r].append(cost)

    def route(r, time, original, label, target=None):
        options = [r, *by_root[r]]
        if target is not None:
            options = options[:options.index(target)]
        elif isinstance(time, int):
            options = [v for v in options if isinstance(birth[v], cp_model.IntVar)
                       or birth[v] < time]
        cost = intvar(0, 7, f'cost_{label}', hint_t(original) if original is not None else 0)
        choices = {}
        for v in options:
            use = boolean(f'read_{label}_{v}', original == v)
            choices[v] = use
            model.add(birth[v] < time).only_enforce_if(use)
            model.add(end[v] >= time).only_enforce_if(use)
            if isinstance(time, int):
                chosen_ends[v].append(use * time)
            else:
                was_read = intvar(0, exit_time, f'last_{label}_{v}',
                                  old_birth.get(target, 0) if original == v else 0)
                model.add(was_read == time).only_enforce_if(use)
                model.add(was_read == 0).only_enforce_if(use.Not())
                chosen_ends[v].append(was_read)
            model.add(cost == tier_vars[v]).only_enforce_if(use)
            if v in active:
                model.add_implication(use, active[v])
        model.add(sum(choices.values()) == (1 if target is None else active[target]))
        if target is not None:
            model.add(cost == 0).only_enforce_if(active[target].Not())
        charge(r, cost)
        return choices

    routed = {}
    for time, op, v, src in arithmetic + fixed_ops:
        options = []
        for i, s in enumerate(src):
            r = root_of[s]
            if r in selected:
                options.append(route(r, time, s, f'{v}_{i}'))
            else:
                charge(r, tier_vars[s])
                options.append(s)
        routed[v] = options
    for r in sorted(selected):
        for v in by_root[r]:
            routed[v] = [route(r, birth[v], copy_sources.get(v), f'{v}_copy', v)]
    for v in outputs:
        assert root_of[v] not in selected
        charge(root_of[v], tier_vars[v])
    for v in [*selected, *replica_vars]:
        model.add_max_equality(end[v], [birth[v], *chosen_ends[v]])

    for r in args.chain:
        assert r in selected
        relay, final = by_root[r]
        model.add(active[relay] == 1)
        model.add(active[final] == 1)
        model.add(routed[final][0][relay] == 1)
        if args.tier_rule == 'distinct':
            model.add_all_different([tier_vars[v] for v in (r, relay, final)])
        elif args.tier_rule == 'descending':
            model.add(tier_vars[r] > tier_vars[relay])
            model.add(tier_vars[relay] > tier_vars[final])
        assert args.tier_rule in ('any', 'distinct', 'descending')
        if args.separated or args.route_menu:
            gaps = [model.new_int_var(0, len(arithmetic), f'gap_{v}') for v in (relay, final)]
            for v, gap in zip((relay, final), gaps):
                model.add_division_equality(gap, birth[v], STRIDE)
            if args.separated:
                model.add(gaps[0] < gaps[1])
        uses = [
            choice
            for _, _, dest, _ in arithmetic
            for choice in routed[dest]
            if isinstance(choice, dict) and any(family[v] == r for v in choice)
        ]
        assert len(uses) == 4
        model.add(sum(choice.get(relay, 0) for choice in uses) >= 1)
        model.add(sum(choice.get(final, 0) for choice in uses) >= args.late)
        model.add(uses[-1].get(final, 0) == 1)
        if args.all_nodes:
            model.add(sum(choice.get(r, 0) for choice in uses) >= 1)
        if args.route_menu:
            rows = [[i, j, *part] for root, i, j, part in
                    json.loads(Path(args.route_menu).read_text()) if root == r]
            source_ids = [model.new_int_var(0, 2, f'source_id_{r}_{i}') for i in range(4)]
            for source_id, choice in zip(source_ids, uses):
                model.add(source_id == choice.get(relay, 0) + 2 * choice.get(final, 0))
            model.add_allowed_assignments([*gaps, *source_ids], rows)

    has_overlap = []
    overlap_roots = selected if args.min_overlaps is not None else args.overlap
    for r in overlap_roots:
        assert r in selected
        overlaps = []
        for i, v in enumerate(by_root[r]):
            for other in [r, *by_root[r][:i]]:
                overlap = model.new_bool_var(f'overlap_{v}_{other}')
                model.add_implication(overlap, active[v])
                model.add(end[other] > birth[v]).only_enforce_if(overlap)
                overlaps.append(overlap)
        if r in args.overlap:
            model.add_bool_or(overlaps)
        flag = model.new_bool_var(f'fork_{r}')
        model.add_max_equality(flag, overlaps or [0])
        has_overlap.append(flag)
    if args.min_overlaps is not None:
        model.add(sum(has_overlap) >= args.min_overlaps)

    lifetimes = {}

    def is_live(v, time):
        key = v, time
        if key not in lifetimes:
            start, finish = birth[v], end[v]
            if isinstance(start, int) and isinstance(finish, int):
                return int(start <= time < finish)
            if isinstance(start, int) and time < start:
                return 0
            live = model.new_bool_var(f'live_{v}_{time}')
            model.add(finish > time).only_enforce_if(live)
            if isinstance(start, int):
                model.add(finish <= time).only_enforce_if(live.Not())
            else:
                born = model.new_bool_var(f'born_{v}_{time}')
                after = model.new_bool_var(f'ends_after_{v}_{time}')
                model.add(start <= time).only_enforce_if(born)
                model.add(start > time).only_enforce_if(born.Not())
                model.add(finish > time).only_enforce_if(after)
                model.add(finish <= time).only_enforce_if(after.Not())
                model.add_min_equality(live, [born, after])
            lifetimes[key] = live
        return lifetimes[key]

    def cut_time(cut):
        return ((cut + 1) // 2) * STRIDE - (cut % 2)

    if args.dual:
        allowed = json.loads(Path(args.dual).read_text())
        # At cost 665 every root attains its priced minimum. Project possible
        # masks onto each concrete replica's tier, conditioned on its lifetime.
        projected = defaultdict(list)
        for key, masks in allowed.items():
            r, cut = map(int, key.split(','))
            time = cut_time(cut)
            union = 0
            for mask in masks:
                union |= mask
            projected[r].append((time, union))
        for v, start in birth.items():
            if v not in tier_choices:
                continue
            cuts = projected[family[v]]
            if isinstance(start, int) and isinstance(end[v], int):
                mask = 127
                for time, possible in cuts:
                    if start <= time < end[v]:
                        mask &= possible
                for t, flag in zip(TIERS, tier_choices[v]):
                    if not mask & (1 << (t - 1)):
                        model.add(flag == 0)
            else:
                for time, possible in cuts:
                    if possible == 127 or time < old_birth[family[v]]:
                        continue
                    model.add(sum(flag for t, flag in zip(TIERS, tier_choices[v])
                                  if possible & (1 << (t - 1))) == 1
                              ).only_enforce_if(is_live(v, time))

    if args.budgets:
        dual = json.loads(Path(args.budgets).read_text())
        penalties = defaultdict(list)
        for cut, t, price in dual['prices']:
            time = cut_time(cut)
            occupants = []
            for v in birth:
                if v in tier_choices:
                    assigned = tier_choices[v][t - 1]
                else:
                    assigned = int(tier_vars[v] == t)
                    if not assigned:
                        continue
                live = is_live(v, time)
                if isinstance(live, int):
                    if not live:
                        continue
                    holding = assigned
                elif isinstance(assigned, int):
                    holding = live
                else:
                    holding = model.new_bool_var(f'occupies_{v}_{cut}_{t}')
                    model.add_min_equality(holding, [live, assigned])
                occupants.append(holding)
                penalties[family[v]].append(price * holding)
            model.add(sum(occupants) == 2*t - 1)
        for r, budget in dual['budgets'].items():
            r = int(r)
            model.add(sum(root_costs[r]) * dual['cost_scale'] + sum(penalties[r]) == budget)
            if args.copy_floors and r in selected:
                model.add(sum(active[v] for v in by_root[r]) >= dual['copy_floors'][str(r)])

    # Each active copy must have a consumer.
    selections = defaultdict(list)
    for routes in routed.values():
        for choice in routes:
            if isinstance(choice, dict):
                for v, selector in choice.items():
                    selections[v].append(selector)
    for v in replica_vars:
        model.add(sum(selections[v]) >= active[v])
    if args.force_extra:
        model.add(sum(active.values()) > len([v for v in replica_vars if v in addr]))
    if args.require_change:
        old_routes = [selector for routes in routed.values() for choice in routes
                      if isinstance(choice, dict) for selector in choice.values()
                      if hints[selector.index][1]]
        model.add(sum(old_routes) < len(old_routes))
    score = sum(objective)
    model.add(score <= args.cap)
    if args.dual or args.budgets:
        assert args.cap <= 665
        model.add(score >= 665)
    if args.max_copies is not None:
        model.add(sum(active.values()) + len(fixed_ops) <= args.max_copies)
    model.minimize(score)
    for variable, value in hints.values():
        model.add_hint(variable, value)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = args.workers
    solver.parameters.random_seed = 106
    solver.parameters.log_search_progress = args.verbose

    def emit(s):
        def value(x):
            return x if isinstance(x, int) else s.value(x)

        events = [(t, op, v) for t, op, v, _ in arithmetic + fixed_ops]
        events.extend((value(birth[v]), 'copy', v) for v in replica_vars if value(active[v]))
        events.sort()
        sources = {
            v: tuple(next(x for x, use in choice.items() if value(use))
                     if isinstance(choice, dict) else choice for choice in routed[v])
            for _, _, v in events}
        last = {v: t for v, t in ((v, 0) for v in range(32))}
        for t, _, v in events:
            last[v] = t
            for x in sources[v]:
                last[x] = t
        for v in outputs:
            last[v] = exit_time
        assert all(last[v] == value(end[v]) for v in last)
        occupied = {}
        addresses = {}

        def allocate(v):
            t = value(tier_vars[v])
            a = next(a for a in range((t-1)**2 + 1, t*t + 1) if a not in occupied)
            occupied[a] = v
            addresses[v] = a
            return a

        lines = [','.join(str(allocate(v)) for v in range(32))]
        for t, op, v in events:
            src = sources[v]
            locations = [addresses[x] for x in src]
            assert all(occupied[a] == x for a, x in zip(locations, src))
            for x in set(src):
                if last[x] == t:
                    del occupied[addresses[x]]
            dst = allocate(v)
            if last[v] == t:
                del occupied[dst]
            lines.append(op + ' ' + ','.join(map(str, [dst, *locations])))
        assert all(occupied[addresses[v]] == v for v in outputs)
        lines.append(','.join(str(addresses[v]) for v in outputs))
        Path(args.output).write_text('\n'.join(lines) + '\n')
        emitted = parse(args.output)
        assert signature(emitted) == signature(data)
        assert sum(tier(emitted[0][v]) for _, v in emitted[-2]) == int(s.objective_value)
        overlaps = sorted({r for r in selected for v in by_root[r] if v in active
                           and value(active[v]) and any(
                               last.get(other, 0) > value(birth[v])
                               for other in [r, *by_root[r][:by_root[r].index(v)]])})
        for r in args.chain:
            rs = [r, *by_root[r]]
            use_partition = [rs.index(x) for _, op, v in events if op == 'mul'
                             for x in sources[v] if x in rs]
            print('chain', r, 'tiers', [value(tier_vars[v]) for v in rs],
                  'addresses', [addresses[v] for v in rs], 'births', [value(birth[v]) for v in rs],
                  'partition', use_partition, flush=True)
        print(f'EMIT score={int(s.objective_value)} copies={len(events)-len(arithmetic)} '
              f'overlap_roots={overlaps} path={args.output}', flush=True)

    class Save(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            emit(self)

    print(f'roots={sorted(selected)} vars={len(model.proto.variables)} '
          f'constraints={len(model.proto.constraints)} freeze={args.freeze}', flush=True)
    status = solver.solve(model, Save())
    print(f'{solver.status_name(status)} objective={solver.objective_value} '
          f'bound={solver.best_objective_bound} branches={solver.num_branches} '
          f'time={solver.wall_time:.2f}', flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--input', default='work/control.ir')
    parser.add_argument('--output', default='work/probe.ir')
    parser.add_argument('--roots', nargs='*', type=int)
    parser.add_argument('--seconds', type=float, default=8)
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--extra', type=int, default=0)
    parser.add_argument('--window', type=int)
    parser.add_argument('--cap', type=int, default=665)
    parser.add_argument('--freeze', action='store_true')
    parser.add_argument('--keep', action='store_true')
    parser.add_argument('--force-extra', action='store_true')
    parser.add_argument('--require-change', action='store_true')
    parser.add_argument('--overlap', nargs='*', type=int, default=[])
    parser.add_argument('--min-overlaps', type=int)
    parser.add_argument('--dual')
    parser.add_argument('--budgets')
    parser.add_argument('--copy-floors', action='store_true')
    parser.add_argument('--slots-per-run', type=int)
    parser.add_argument('--max-copies', type=int)
    parser.add_argument('--verbose', action='store_true')
    parser.add_argument('--chain', nargs='+', type=int, default=[])
    parser.add_argument('--late', type=int, default=2)
    parser.add_argument('--separated', action='store_true')
    parser.add_argument('--all-nodes', action='store_true')
    parser.add_argument('--tier-rule', default='distinct')
    parser.add_argument('--route-menu')
    args = parser.parse_args()
    data = parse(args.input)
    if args.roots is None:
        addr, birth, root, _, copies, _, _, reads, ends = data
        print('incumbent', sum(tier(addr[v]) for _, v in reads))
        for r in range(32):
            rcopies = [(t, v, src[0]) for t, _, v, src in copies if root[v] == r]
            uses = [(t // STRIDE, v) for t, v in reads if root[v] == r]
            print(r, 'home tier', tier(addr[r]), 'copies',
                  [(t // STRIDE, t % STRIDE, v, src, tier(addr[v])) for t, v, src in rcopies],
                  'uses', uses, 'ends', [(v, ends[v] // STRIDE) for _, v, _ in rcopies])
    else:
        solve(args, data)


if __name__ == '__main__':
    main()

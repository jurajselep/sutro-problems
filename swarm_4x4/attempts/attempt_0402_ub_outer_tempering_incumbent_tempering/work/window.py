"""Joint dependency scheduling and physical coloring within a frozen IR window."""
import argparse
from collections import defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path

import matmul
from ortools.sat.python import cp_model


def parse(path):
    lines = Path(path).read_text().splitlines()
    addresses = dict(enumerate(map(int, lines[0].split(',')), -32))
    resident = {a: v for v, a in addresses.items()}
    code = {}
    root = {v: v for v in addresses}
    for v, line in enumerate(lines[1:-1]):
        op, rest = line.split()
        a, *args = map(int, rest.split(','))
        sources = tuple(resident[s] for s in args)
        code[v] = op, sources
        root[v] = root[sources[0]] if op == 'copy' else v
        resident[a] = v
        addresses[v] = a
    output = [resident[int(a)] for a in lines[-1].split(',')]
    return lines, addresses, code, root, output


def tier(a):
    return isqrt(a - 1) + 1


def solve(args):
    lines, address, code, root, output = parse(args.input)
    left, right = args.left, args.right
    inside = list(range(left, right))
    anchors = {}
    incoming = set(dict(zip((address[v] for v in range(-32, left)),
                            range(-32, left))).values())
    if args.exit_color:
        assert right == len(code)
    outgoing = {v for v in output if v < right}
    outgoing.update(s for v in range(right, len(code)) for s in code[v][1] if s < right)
    base_score = matmul.score_4x4('\n'.join(lines) + '\n')
    fixed_cost = base_score
    fixed_cost -= sum(tier(address[s]) for v in inside for s in code[v][1])
    if args.exit_color:
        fixed_cost -= sum(tier(address[v]) for v in output)
    print(f'window=[{left},{right}) baseline_window={base_score-fixed_cost} outside={fixed_cost}', flush=True)
    m = cp_model.CpModel()
    added = set()
    for donor, anchor in args.add_copy:
        assert left <= anchor < right
        assert donor in incoming or donor in inside
        v = len(code)
        code[v] = 'copy', (donor,)
        root[v] = root[donor]
        address[v] = address[donor]
        inside.append(v)
        anchors[v] = anchor
        added.add(v)
    schedule_hint = sorted(inside, key=lambda v: (anchors.get(v, v), v not in added))
    home = {v: i for i, v in enumerate(schedule_hint, 1)}
    horizon = len(inside)
    absent = set(args.drop)
    optional = set(args.optional) | absent | added
    assert all(v in inside and v not in outgoing and code[v][0] == 'copy' for v in optional)
    keep = {v: m.new_bool_var(f'keep{v}') for v in optional}
    for v in absent:
        m.add(keep[v] == 0)
    if args.require_add:
        for v in added:
            m.add(keep[v] == 1)
    if args.force_drop:
        m.add(sum(keep.values()) <= len(keep) - 1)
    pos, bounds = {}, {}
    for v in inside:
        band = args.band if not args.moves or v in args.moves else 0
        lo, hi = max(1, home[v]-band), min(horizon, home[v]+band)
        bounds[v] = lo, hi
        domain = cp_model.Domain.from_intervals([[lo, hi]] + ([[horizon+1+v-left]*2] if v in optional else []))
        pos[v] = m.new_int_var_from_domain(domain, f'p{v}')
        if v in optional:
            m.add(pos[v] <= hi).only_enforce_if(keep[v])
            m.add(pos[v] == horizon+1+v-left).only_enforce_if(~keep[v])
            m.add_hint(keep[v], int(v not in absent|added))
        if v not in absent:
            m.add_hint(pos[v], home[v] if v not in added else horizon+1+v-left)
    m.add_all_different(pos.values())
    for first, last in args.packet:
        assert first <= last and first in inside and last in inside
        for v in range(first, last):
            m.add(pos[v] < pos[v+1])
    for a, b in args.before:
        m.add(pos[a] < pos[b])
    if args.fix_mul:
        mults = [v for v in inside if code[v][0] == 'mul']
        for a, b in zip(mults, mults[1:]):
            m.add(pos[a] < pos[b])

    # Each reassociation preserves an add's output as a polynomial at the boundary.
    routes = {v: [(None, code[v][1])] for v in inside}
    consumer_counts = defaultdict(int)
    for _, sources in code.values():
        for s in sources:
            consumer_counts[s] += 1
    claimed = set()
    switches = []
    for v in args.tree:
        a, b = code[v][1]
        if a not in inside or code[a][0] != 'add' or consumer_counts[a] != 1:
            a, b = b, a
        assert a in inside and code[a][0] == code[v][0] == 'add'
        assert consumer_counts[a] == 1 and a not in outgoing
        assert not {a, v} & claimed
        claimed.update([a, v])
        leaves = (*code[a][1], b)
        picks = [m.new_bool_var(f'tree{v}_{j}') for j in (2, 0, 1)]
        m.add_exactly_one(picks)
        switches.append(picks)
        m.add_hint(picks[0], 1)
        routes[a] = [(p, tuple(x for j, x in enumerate(leaves) if j != k))
                     for k, p in zip((2, 0, 1), picks)]
        routes[v] = [(p, (a, leaves[k])) for k, p in zip((2, 0, 1), picks)]

    for final in args.full_tree:
        internals, leaves = [], []

        def collect(v):
            if v in inside and code[v][0] == 'add' and (v == final or
                    (consumer_counts[v] == 1 and v not in outgoing)):
                internals.append(v)
                for s in code[v][1]:
                    collect(s)
            else:
                leaves.append(v)

        collect(final)
        assert len(internals) == 3 and len(leaves) == 4
        assert not set(internals) & claimed
        claimed.update(internals)
        x, y, z = sorted(internals)
        options = []
        for a, b in combinations(leaves, 2):
            c, d = [leaf for leaf in leaves if leaf not in (a, b)]
            options += [((a,b), (x,c), (y,d)), ((a,b), (x,d), (y,c))]
            if leaves.index(a) == 0:
                options.append(((a,b), (c,d), (x,y)))
        picks = [m.new_bool_var(f'full{final}_{j}') for j in range(len(options))]
        m.add_exactly_one(picks)
        switches.append(picks)
        for k, v in enumerate((x,y,z)):
            routes[v] = [(flag, shape[k]) for flag, shape in zip(picks, options)]
        for j, shape in enumerate(options):
            if all(set(code[v][1]) == set(part) for v, part in zip((x,y,z), shape)):
                m.add_hint(picks[j], 1)

    # Canonicalize common alternatives per operand to avoid duplicate edges.
    for v in inside:
        if len(routes[v]) == 1:
            continue
        routes[v] = [(flag, tuple(sorted(s))) for flag, s in routes[v]]

    reads = defaultdict(list)
    selected_sources = defaultdict(list)
    alternatives = defaultdict(list)
    for s in sorted((incoming | set(inside)) - absent):
        alternatives[root[s]].append(s)
    for v in inside:
        for condition, sources in routes[v]:
            for j, s in enumerate(sources):
                possible = alternatives[root[s]] if root[s] in args.route else [s]
                possible = [x for x in possible if x != v and x not in absent and
                            (x in incoming or bounds[x][0] < bounds[v][1])]
                if len(possible) == 1:
                    picks = [condition if condition is not None else keep.get(v)]
                else:
                    picks = [m.new_bool_var(f'use{v}_{j}_{s}_{x}') for x in possible]
                    present = condition if condition is not None else keep.get(v, 1)
                    m.add(sum(picks) == present)
                    for x, pick in zip(possible, picks):
                        m.add_hint(pick, int(x == s and condition is None and v not in absent))
                if not possible and condition is None and v not in optional:
                    m.add_bool_or([])
                if not possible and v in optional:
                    m.add(keep[v] == 0)
                for x, pick in zip(possible, picks):
                    reads[x].append((v, pick))
                    selected_sources[v, j].append((x, pick))
                    if x in keep:
                        if pick is None:
                            m.add(keep[x] == 1)
                        else:
                            m.add_implication(pick, keep[x])
                    if x in inside:
                        c = m.add(pos[x] < pos[v])
                        if pick is not None:
                            c.only_enforce_if(pick)

    for r, x in args.must_read:
        enabled = [flag if flag is not None else 1
                   for (v, _), choices in selected_sources.items() if v == r
                   for s, flag in choices if s == x]
        m.add(sum(enabled) == 1)

    # Pinned cells get singleton resource classes. Other cells in each tier are
    # interchangeable, with capacity exactly equal to their physical count.
    pinned = incoming | (outgoing if not args.exit_color else set())
    values = set(reads) | set(inside) | outgoing
    fixed_addresses = set() if args.pool else {address[v] for v in values & pinned}
    if args.pool:
        assert args.exit_color
    classes = [[a] for a in sorted(fixed_addresses)]
    for t in range(1, args.tiers + 1):
        group = [a for a in range((t-1)**2+1, t*t+1) if a not in fixed_addresses]
        if group:
            classes.append(group)
    by_class = defaultdict(list)
    demand = defaultdict(list)
    occupants = {}
    starts, ends = {}, {}
    costs = []
    early_costs = []
    cut = args.early_charge[0] if args.early_charge else left
    strict_tiers = dict(args.set_tier)
    for v in sorted(values):
        begin = pos[v] if v in inside else 0
        finish = m.new_int_var(0, horizon+1, f'end{v}')
        actual_reads = []
        for r, pick in reads[v]:
            if pick is None:
                actual_reads.append(pos[r])
            else:
                at = m.new_int_var(0, horizon, f'last{v}_{r}_{len(actual_reads)}')
                m.add(at == pos[r]).only_enforce_if(pick)
                m.add(at == 0).only_enforce_if(~pick)
                actual_reads.append(at)
        if v in outgoing:
            m.add(finish == horizon+1)
        elif v in optional:
            # An omitted copy occupies no resource. Its sentinel position
            # appears only in all-different and disabled dependencies.
            m.add_max_equality(finish, [0] + actual_reads)
            m.add(finish > begin).only_enforce_if(keep[v])
        elif v in inside:
            # Every write occupies its cell even when routed reads bypass it.
            m.add_max_equality(finish, [begin+1] + actual_reads)
        else:
            m.add_max_equality(finish, [0] + actual_reads)
        starts[v], ends[v] = begin, finish
        span = m.new_int_var(0, horizon+1, f'span{v}')
        present = keep.get(v)
        if present is not None:
            m.add(span == finish-begin).only_enforce_if(present)
            m.add(span == 0).only_enforce_if(~present)
        else:
            m.add(span == finish-begin)
        options = []
        for q, group in enumerate(classes):
            t = tier(group[0])
            if args.no_exit_spill and v in outgoing and t > 4:
                continue
            if v in strict_tiers and t != strict_tiers[v]:
                continue
            if v in pinned and address[v] not in group:
                continue
            if v not in pinned and abs(t-tier(address[v])) > args.tier_band:
                continue
            flag = m.new_bool_var(f'c{v}_{q}')
            options.append((q, flag))
            slot = m.new_optional_interval_var(begin, span, finish, flag, f'i{v}_{q}')
            by_class[q].append(slot)
            m.add_hint(flag, int(address[v] in group and v not in absent|added))
        if present is None:
            m.add_exactly_one(flag for _, flag in options)
        else:
            m.add(sum(flag for _, flag in options) == present)
        occupants[v] = options
        price = m.new_int_var(0, args.tiers, f'tier{v}')
        m.add(price == sum(tier(classes[q][0])*flag for q, flag in options))
        if args.exit_color and v in outgoing:
            costs.append(price)
        conditional_counts = defaultdict(int)
        for _, pick in reads[v]:
            if pick is not None:
                conditional_counts[pick.index] += 1
        aggregated = set()
        for switch in switches:
            counts = [conditional_counts[f.index] for f in switch]
            if not args.early_charge and min(counts) > 0 and len(set(counts)) == 1:
                costs.append(counts[0]*price)
                aggregated.update(f.index for f in switch)
        for r, pick in reads[v]:
            if pick is None:
                costs.append(price)
                if anchors.get(r, r) < cut:
                    early_costs.append(price)
            elif pick.index not in aggregated:
                paid = m.new_int_var(0, args.tiers, f'cost{v}_{r}_{len(costs)}')
                m.add(paid == price).only_enforce_if(pick)
                m.add(paid == 0).only_enforce_if(~pick)
                costs.append(paid)
                if anchors.get(r, r) < cut:
                    early_costs.append(paid)

    if args.early_charge:
        baseline = sum(tier(address[s]) for r in range(left, cut) for s in code[r][1])
        low, high = args.early_charge[1:]
        m.add_linear_constraint(sum(early_costs), baseline + low, baseline + high)

    if args.max_retiers is not None:
        m.add(sum(flag for v, options in occupants.items() for q, flag in options
                  if v not in added and tier(classes[q][0]) != tier(address[v]))
              <= args.max_retiers)
    for cut, limit in args.frontier:
        time = home[cut] - 1
        deviations = []
        for v, options in occupants.items():
            cheap_options = [flag for q, flag in options if tier(classes[q][0]) <= 2]
            if not cheap_options:
                continue
            baseline_active = (v not in added and tier(address[v]) <= 2 and
                               (v not in inside or home[v] <= time) and
                               (v in outgoing or any(v in code[k][1] for k in inside
                                                     if k not in added and home[k] > time)))
            cheap = m.new_bool_var(f'cheap{v}_{cut}')
            m.add(cheap == sum(cheap_options))
            started = m.new_bool_var(f'frontier_start{v}_{cut}')
            m.add(starts[v] <= time).only_enforce_if(started)
            m.add(starts[v] > time).only_enforce_if(~started)
            pending = m.new_bool_var(f'frontier_end{v}_{cut}')
            m.add(ends[v] > time).only_enforce_if(pending)
            m.add(ends[v] <= time).only_enforce_if(~pending)
            active = m.new_bool_var(f'frontier_active{v}_{cut}')
            m.add_bool_and([cheap, started, pending]).only_enforce_if(active)
            m.add_bool_or([~cheap, ~started, ~pending, active])
            deviations.append(~active if baseline_active else active)
        m.add(sum(deviations) <= limit)

    for q, slots in by_class.items():
        if len(classes[q]) == 1:
            m.add_no_overlap(slots)
        else:
            m.add_cumulative(slots, [1]*len(slots), len(classes[q]))

    # Time-indexed redundant capacity rows link occupancy to the objective.
    if args.index:
        for v in sorted(values):
            for time in range(0, horizon+1):
                if time < (bounds[v][0] if v in inside else 0):
                    continue
                started = m.new_bool_var(f'b{v}_{time}')
                m.add(starts[v] <= time).only_enforce_if(started)
                m.add(starts[v] > time).only_enforce_if(~started)
                pending = m.new_bool_var(f'e{v}_{time}')
                m.add(ends[v] > time).only_enforce_if(pending)
                m.add(ends[v] <= time).only_enforce_if(~pending)
                for q, color in occupants[v]:
                    live = m.new_bool_var(f'l{v}_{q}_{time}')
                    m.add_bool_and([started, pending, color]).only_enforce_if(live)
                    m.add_bool_or([~started, ~pending, ~color, live])
                    demand[q,time].append(live)
        for (q, time), live in demand.items():
            m.add(sum(live) <= len(classes[q]))

    score = sum(costs) + fixed_cost
    m.add(score <= args.cap)
    m.minimize(score)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_workers = args.workers
    solver.parameters.random_seed = 402
    solver.parameters.linearization_level = args.linear
    solver.parameters.log_search_progress = args.log

    class Reporter(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            alloc = {}
            for q, group in enumerate(classes):
                items = [(self.value(starts[v]), self.value(ends[v]), v)
                         for v, options in occupants.items()
                         if any(c == q and self.value(flag) for c, flag in options)]
                free_at = {a: 0 for a in group}
                for start, end, v in sorted(items):
                    alts = [a for a in group if free_at[a] <= start]
                    a = address[v] if v in pinned or address[v] in alts else min(alts)
                    assert a in alts
                    free_at[a] = end
                    alloc[v] = a
            data = []
            for v in sorted(inside, key=lambda v: self.value(pos[v])):
                if v in keep and not self.value(keep[v]):
                    continue
                op = code[v][0]
                args_written = [alloc[v]]
                for j in range(len(code[v][1])):
                    [x] = [x for x, flag in selected_sources[v,j]
                           if flag is None or self.value(flag)]
                    args_written.append(alloc[x])
                data.append(op+' '+','.join(map(str,args_written)))
            tail = lines[right+1:] if not args.exit_color else [','.join(str(alloc[v]) for v in output)]
            ir = '\n'.join(lines[:left+1] + data + tail) + '\n'
            got = matmul.score_4x4(ir)
            assert got == self.value(score), (got, self.value(score))
            Path(args.output).write_text(ir)
            print(f'canonical={got} output={args.output}', flush=True)
            if got < 665:
                self.stop_search()

    status = solver.solve(m, Reporter())
    print(solver.response_stats(), flush=True)
    if status == cp_model.MODEL_INVALID:
        print(solver.solution_info())


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--input', default='work/control.ir')
    p.add_argument('--output', default='work/probe.ir')
    p.add_argument('--left', type=int, default=74)
    p.add_argument('--right', type=int, default=115)
    p.add_argument('--band', type=int, default=4)
    p.add_argument('--tier-band', type=int, default=7)
    p.add_argument('--tiers', type=int, default=7)
    p.add_argument('--seconds', type=float, default=20)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--cap', type=int, default=664)
    p.add_argument('--linear', type=int, default=2)
    p.add_argument('--optional', type=int, nargs='*', default=[])
    p.add_argument('--drop', type=int, nargs='*', default=[])
    p.add_argument('--route', type=int, nargs='*', default=[])
    p.add_argument('--tree', type=int, nargs='*', default=[])
    p.add_argument('--full-tree', type=int, nargs='*', default=[])
    p.add_argument('--add-copy', type=int, nargs=2, action='append', default=[])
    p.add_argument('--set-tier', type=int, nargs=2, action='append', default=[])
    p.add_argument('--moves', type=int, nargs='*', default=[])
    p.add_argument('--early-charge', type=int, nargs=3)
    p.add_argument('--frontier', type=int, nargs=2, action='append', default=[])
    p.add_argument('--packet', type=int, nargs=2, action='append', default=[])
    p.add_argument('--max-retiers', type=int)
    p.add_argument('--must-read', type=int, nargs=2, action='append', default=[])
    p.add_argument('--before', type=int, nargs=2, action='append', default=[])
    for flag in ('fix-mul', 'index', 'force-drop', 'exit-color', 'pool', 'require-add', 'no-exit-spill', 'log'):
        p.add_argument('--'+flag, action='store_true')
    solve(p.parse_args())

"""Solve the frozen window with CP-SAT. Indices are zero-based instruction indices."""
import argparse
from collections import defaultdict
from itertools import combinations, pairwise
from math import isqrt
from pathlib import Path

import matmul
from ortools.sat.python import cp_model


def tier(address):
    return isqrt(address - 1) + 1


def read_trace(path):
    lines = Path(path).read_text().splitlines()
    addresses = list(map(int, lines[0].split(',')))
    memory = {a: v for v, a in enumerate(addresses)}
    roots = list(range(32))
    code = {}
    for v, line in enumerate(lines[1:-1], 32):
        op, args = line.split()
        a, *sources = map(int, args.split(','))
        ins = tuple(memory[s] for s in sources)
        code[v] = (op, ins)
        roots.append(roots[ins[0]] if op == 'copy' else v)
        memory[a] = v
        addresses.append(a)
    outputs = [memory[int(a)] for a in lines[-1].split(',')]
    return lines, addresses, roots, code, outputs


def main(args):
    lines, addr, roots, code, outputs = read_trace(args.input)
    left, right = args.left + 32, args.right + 32
    window = list(range(left, right))
    exterior = set(outputs)
    users = defaultdict(list)
    for v, (_, sources) in code.items():
        for source in sources:
            users[source].append(v)
        if v >= right:
            exterior.update(sources)
    before = set({a: v for v, a in enumerate(addr[:left])}.values())
    assert {v for v in exterior if v < left} <= before
    baseline = matmul.score_4x4('\n'.join(lines))
    old_window = sum(tier(addr[s]) for v in window for s in code[v][1])
    relay = len(addr)
    if args.relay is not None:
        source = args.relay
        assert source in before or source in window
        code[relay] = ('copy', (source,))
        roots.append(roots[source])
    inside = window + ([relay] if args.relay is not None else [])
    horizon = len(inside)
    position = {}
    model = cp_model.CpModel()
    optional = {}
    if args.relay is not None:
        optional[relay] = model.new_bool_var('relay')
        if args.require_relay:
            model.add(optional[relay] == 1)
    if args.drop:
        for v in window:
            if code[v][0] == 'copy' and v not in exterior:
                if not args.drop_only or v-32 in args.drop_only:
                    optional[v] = model.new_bool_var(f'keep{v}')
    if args.require_drop:
        if not any(v in optional for v in window):
            raise ValueError('No eligible copy to drop')
        model.add_bool_or([~optional[v] for v in window if v in optional])
    for v, keep in optional.items():
        model.add_hint(keep, v != relay)
    slots = []
    for v in inside:
        lo, hi = max(0, v-left-args.band), min(horizon-1, v-left+args.band)
        if args.active and v != relay and not args.active[0] <= v-32 < args.active[1]:
            lo = hi = v-left
        if v == relay:
            lo, hi = 0, horizon-1
            if args.relay_range:
                lo = max(lo, args.relay_range[0]-args.left)
                hi = min(hi, args.relay_range[1]-args.left-1)
        p = model.new_int_var(lo, hi, f'p{v}')
        position[v] = p
        if v in optional:
            iv = model.new_optional_fixed_size_interval_var(p, 1, optional[v], '')
        else:
            iv = model.new_fixed_size_interval_var(p, 1, '')
        slots.append(iv)
        if v != relay:
            model.add_hint(p, v-left)
    model.add_no_overlap(slots)
    if not optional:
        model.add_all_different(list(position.values()))
    if args.preserve:
        sequence = [v for v in window if (code[v][0] == 'copy') == (args.preserve == 'copies')
                    and v not in optional]
        for v, w in pairwise(sequence):
            model.add(position[v] < position[w])
    for before_op, after_op in args.edge:
        model.add(position[before_op + 32] < position[after_op + 32])
    for block_group in args.blocks:
        packets = []
        for instruction in block_group:
            v = 32 + instruction
            packet = [position[v]]
            packet.extend(position[u] for u in users[v]
                          if u in position and code[u][0] == 'mul')
            head = model.new_int_var(0, horizon-1, f'head{v}')
            tail = model.new_int_var(1, horizon, f'tail{v}')
            span = model.new_int_var(1, horizon, f'span{v}')
            model.add_min_equality(head, packet)
            model.add_max_equality(tail, [p+1 for p in packet])
            packets.append(model.new_interval_var(head, span, tail, f'packet{v}'))
        model.add_no_overlap(packets)
    for phase_start, phase_stop, *axis_roots in args.axis:
        packets = []
        phase = [v for v in window if phase_start <= v-32 < phase_stop]
        for root in axis_roots:
            packet = [position[v] for v in phase if
                      ((code[v][0] == 'mul' and root in [roots[s] for s in code[v][1]])
                       or (code[v][0] == 'copy' and root == roots[v]))]
            if args.relay is not None and roots[relay] == root:
                if not args.require_relay:
                    raise ValueError('Axis grouping a relay requires its presence')
                packet.append(position[relay])
            assert len(packet) >= 4
            head = model.new_int_var(0, horizon-1, f'axis_head{root}')
            tail = model.new_int_var(1, horizon, f'axis_tail{root}')
            span = model.new_int_var(len(packet), horizon, f'axis_span{root}')
            model.add_min_equality(head, packet)
            model.add_max_equality(tail, [p+1 for p in packet])
            packets.append(model.new_interval_var(head, span, tail, f'axis{root}'))
        model.add_no_overlap(packets)
    choices = defaultdict(list)
    for v in sorted(before | set(inside)):
        choices[roots[v]].append(v)
    route_roots = {roots[x] for x in args.route}
    if args.relay is not None:
        route_roots.add(roots[relay])

    # Select a complete parenthesization of each maximal in-window sum tree.
    # Each original internal addition still has one definition slot.
    tree = {}
    tree_read_count = defaultdict(int)
    seen = set()
    if args.trees:
        def collect(v, root):
            if v in window and code[v][0] == 'add' and (
                v == root or (len(users[v]) == 1 and v not in exterior)
            ):
                a, b = code[v][1]
                la, na = collect(a, root)
                lb, nb = collect(b, root)
                return la + lb, na + nb + [v]
            return [v], []

        def recipes(leaves, nodes):
            if not nodes:
                yield []
            else:
                for pair in combinations(leaves, 2):
                    remainder = [v for v in leaves if v not in pair]
                    for tail in recipes(remainder + nodes[:1], nodes[1:]):
                        yield [tuple(sorted(pair))] + tail

        for root in reversed(window):
            if root in seen or code[root][0] != 'add':
                continue
            leaves, nodes = collect(root, root)
            if len(nodes) < 2:
                continue
            seen.update(nodes)
            for term in leaves + nodes[:-1]:
                tree_read_count[term] += 1
            flags = []
            for i, recipe in enumerate(recipes(leaves, nodes)):
                flag = model.new_bool_var(f'tree{root}_{i}')
                flags.append(flag)
                model.add_hint(flag, all(tuple(sorted(code[v][1])) == pair
                                         for v, pair in zip(nodes, recipe)))
                for v, pair in zip(nodes, recipe):
                    for j, source in enumerate(pair):
                        tree.setdefault((v, j), defaultdict(list))[source].append(flag)
            model.add_exactly_one(flags)

    reads = defaultdict(list)
    routed = {}
    for v in inside:
        sources = code[v][1]
        if (v, 0) in tree:
            sources = tuple(sorted(sources))
        for j, original in enumerate(sources):
            cases = tree.get((v, j))
            if cases:
                candidates = cases
            elif args.routes or roots[original] in route_roots:
                candidates = [s for s in choices[roots[original]]
                              if s != v and not (v == relay and s == relay)
                              and (args.radius is None or s == relay
                                   or abs(s-original) <= args.radius)]
            else:
                candidates = [original]
            assert original in candidates
            selectors = {}
            needed = optional.get(v)
            for s in candidates:
                take = None
                if len(candidates) != 1 or needed is not None:
                    take = model.new_bool_var(f'r{v}_{j}_{s}')
                    selectors[s] = take
                    model.add_hint(take, s == original and v != relay)
                if cases:
                    if take is not None:
                        model.add(take == sum(cases[s]))
                    else:
                        model.add(sum(cases[s]) == 1)
                if s in optional:
                    if take is None:
                        model.add(optional[s] == 1)
                    else:
                        model.add_implication(take, optional[s])
                if s in position:
                    precedence = model.add(position[s] < position[v])
                    if take is not None:
                        precedence.only_enforce_if(take)
                reads[s].append((v, j, take, original))
            if selectors:
                model.add(sum(selectors.values()) == (1 if needed is None else needed))
            routed[v, j] = (original, selectors)

    if args.relay_fanout:
        model.add(sum(take for _, _, take, _ in reads[relay] if take is not None)
                  >= args.relay_fanout)
    defined = sorted((before & (set(reads) | exterior)) | set(inside))
    fixed = {v: addr[v] for v in defined if v in before or v in exterior}
    # Addresses reserved at either boundary have individual resources.
    # All other addresses in the same tier are interchangeable.
    carry_addresses = {a for v, a in fixed.items() if v in before and v in exterior}
    max_tier = max(map(tier, addr))
    pinned = set(fixed.values())
    if args.frontier:
        pivot, threshold, changes = args.frontier
        tracked = range(1, threshold**2+1)
        pinned.update(tracked)
    groups = [(a,) for a in sorted(pinned)]
    for t in range(1, max_tier+1):
        pool = tuple(a for a in range((t-1)**2+1, t*t+1) if a not in pinned)
        if pool:
            groups.append(pool)
    groups_by_value = {}
    intervals = defaultdict(list)
    by_tier = defaultdict(list)
    tier_vars = {}
    lifetime = {}
    for v in defined:
        start = position.get(v, 0)
        if v in exterior:
            end = horizon
        else:
            terms = [start+1] if v in optional else [start]
            terms.extend([start+1] if v in position else [])
            for dest, j, take, original in reads[v]:
                p = position[dest]
                if take is None:
                    terms.append(p)
                else:
                    conditional = model.new_int_var(0, horizon-1, f'last{v}_{dest}_{j}')
                    model.add(conditional == p).only_enforce_if(take)
                    model.add(conditional == 0).only_enforce_if(~take)
                    model.add_hint(conditional, dest-left if original == v and dest != relay else 0)
                    terms.append(conditional)
            end = model.new_int_var(0, horizon, f'e{v}')
            model.add_max_equality(end, terms)
            if v != relay:
                base_end = max([v-left+1 if v in position else 0]
                               + [dest-left for dest, _, _, original in reads[v]
                                  if original == v and dest != relay])
                model.add_hint(end, base_end)
        size = model.new_int_var(0, horizon, f'd{v}')
        model.add(size == end-start)
        lifetime[v] = (start, end)
        if v in fixed:
            a = fixed[v]
            idx = groups.index((a,))
            iv = model.new_interval_var(start, size, end, '')
            intervals[idx].append(iv)
            by_tier[tier(a)].append(iv)
            tier_vars[v] = tier(a)
        else:
            flags = {}
            costs = []
            for idx, group in enumerate(groups):
                if group[0] in carry_addresses:
                    continue
                t = tier(group[0])
                if v != relay and abs(t-tier(addr[v])) > args.tier_band:
                    continue
                flag = model.new_bool_var(f'c{v}_{idx}')
                flags[idx] = flag
                if v != relay:
                    model.add_hint(flag, addr[v] in group)
                iv = model.new_optional_interval_var(start, size, end, flag, '')
                intervals[idx].append(iv)
                by_tier[t].append(iv)
                costs.append(t*flag)
            groups_by_value[v] = flags
            model.add(sum(flags.values()) == optional.get(v, 1))
            vt = model.new_int_var(0, max_tier, f't{v}')
            model.add(vt == sum(costs))
            tier_vars[v] = vt
    for instruction, lo, hi in args.color:
        t = tier_vars[relay if instruction == -1 else instruction + 32]
        model.add(t >= lo)
        model.add(t <= hi)
    for idx, group in enumerate(groups):
        if len(group) == 1:
            model.add_no_overlap(intervals[idx])
        else:
            model.add_cumulative(intervals[idx], [1]*len(intervals[idx]), len(group))
    for t, ivs in by_tier.items():
        model.add_cumulative(ivs, [1]*len(ivs), 2*t-1)

    if args.different_tier:
        changed = []
        for v in window:
            if v in fixed or not users[v]:
                continue
            t = tier_vars[v]
            flag = model.new_bool_var(f'tier_diff{v}')
            model.add(t != tier(addr[v])).only_enforce_if(flag)
            model.add(t == tier(addr[v])).only_enforce_if(~flag)
            changed.append(flag)
        model.add(sum(changed) >= args.different_tier)
    if args.frontier:
        # Compare the shared cheap-address state on the two sides of the
        # internal cut with the incumbent's physical resident identities.
        after = pivot-left+32-1
        incumbent_cut = {}
        for v in defined:
            if v != relay and v < pivot+32 and (
                v in exterior or any(u >= pivot+32 for u in users[v])
            ):
                incumbent_cut[addr[v]] = v
        matches = []
        new_occupants = []
        for v in defined:
            if v in fixed:
                if fixed[v] not in tracked:
                    continue
                candidates = {groups.index((fixed[v],)): None}
            else:
                candidates = {idx: flag for idx, flag in groups_by_value[v].items()
                              if groups[idx][0] in tracked}
                if not candidates:
                    continue
            start, end = lifetime[v]
            born = model.new_bool_var(f'born_at_cut{v}')
            living = model.new_bool_var(f'living_at_cut{v}')
            present = model.new_bool_var(f'present_at_cut{v}')
            model.add(start <= after).only_enforce_if(born)
            model.add(start > after).only_enforce_if(~born)
            model.add(end > after).only_enforce_if(living)
            model.add(end <= after).only_enforce_if(~living)
            model.add_min_equality(present, [born, living])
            for idx, flag in candidates.items():
                a = groups[idx][0]
                owner = incumbent_cut.get(a)
                if owner is not None and owner != v:
                    continue
                if flag is None:
                    active = present
                else:
                    active = model.new_bool_var(f'cut{v}_{a}')
                    model.add_min_equality(active, [present, flag])
                if owner == v:
                    matches.append(active)
                else:
                    new_occupants.append(active)
        occupied = sum(a in incumbent_cut for a in tracked)
        model.add(occupied-sum(matches)+sum(new_occupants) <= changes)

    costs = []
    promotions = []
    for v in defined:
        t = tier_vars[v]
        for dest, j, take, original in reads[v]:
            if take is None:
                charge = t
            elif isinstance(t, int):
                charge = t*take
            else:
                charge = model.new_int_var(0, max_tier, f'cost{dest}_{j}_{v}')
                model.add(charge == t).only_enforce_if(take)
                model.add(charge == 0).only_enforce_if(~take)
                model.add(charge >= take)
                model.add(charge <= max_tier*take)
                model.add(charge <= t)
                model.add(charge >= t-max_tier*(1-take))
            if (dest, j) not in tree:
                costs.append(charge)
            if args.promote is not None and dest != relay:
                old = tier(addr[original])
                if isinstance(charge, int):
                    promotions.append(max(0, charge-old))
                else:
                    increase = model.new_int_var(0, max_tier-old, '')
                    model.add_max_equality(increase, [charge-old, 0])
                    promotions.append(increase)
    costs.extend(count*tier_vars[v] for v, count in tree_read_count.items())
    if args.promote is not None:
        model.add(sum(promotions) <= args.promote)
    score = baseline-old_window+sum(costs)
    model.add(score <= args.cap)
    model.minimize(score)

    class Emit(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            colors = fixed.copy()
            occupants = defaultdict(list)
            for v in fixed:
                s, e = (self.value(z) for z in lifetime[v])
                if s < e:
                    occupants[groups.index((colors[v],))].append((s, e, v))
            for v, flags in groups_by_value.items():
                for idx, flag in flags.items():
                    if self.value(flag):
                        s, e = (self.value(z) for z in lifetime[v])
                        occupants[idx].append((s, e, v))
            for idx, vals in occupants.items():
                available = {a: 0 for a in groups[idx]}
                for s, e, v in sorted(vals):
                    a = next(a for a in sorted(available) if available[a] <= s)
                    colors[v] = a
                    available[a] = e
            emitted = []
            for v in sorted(inside, key=lambda v: self.value(position[v])):
                if v in optional and not self.value(optional[v]):
                    continue
                op, ins = code[v]
                operands = []
                for j in range(len(ins)):
                    original, selectors = routed[v, j]
                    source = (next(s for s, flag in selectors.items() if self.value(flag))
                              if selectors else original)
                    operands.append(colors[source])
                emitted.append(op+' '+','.join(map(str, [colors[v]] + operands)))
            out = '\n'.join(lines[:args.left+1]+emitted+lines[args.right+1:])+'\n'
            actual = matmul.score_4x4(out)
            assert actual == self.value(score), (actual, self.value(score))
            Path(args.output).write_text(out)
            print('canonical', actual, 'seconds', self.wall_time, flush=True)
            if actual < baseline:
                self.stop_search()

    print('frozen window', args.left, args.right, 'cost', old_window,
          'boundary inputs', len(before & set(defined)),
          'boundary outputs', len(exterior & set(inside)), 'model', model.model_stats(), flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_workers = args.workers
    solver.parameters.random_seed = 276
    solver.parameters.log_search_progress = args.log
    solver.parameters.symmetry_level = args.symmetry
    solver.parameters.cp_model_probing_level = args.probing
    solver.parameters.linearization_level = args.linearization
    status = solver.solve(model, Emit())
    print(solver.response_stats(), flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--left', type=int, required=True)
    ap.add_argument('--right', type=int, required=True)
    ap.add_argument('--input', default='work/control.ir')
    ap.add_argument('--output', default='work/probe.ir')
    ap.add_argument('--seconds', type=float, default=30)
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--cap', type=int, default=664)
    ap.add_argument('--band', type=int, default=250)
    ap.add_argument('--tier-band', type=int, default=7)
    ap.add_argument('--routes', action='store_true')
    ap.add_argument('--route', type=int, action='append', default=[])
    ap.add_argument('--radius', type=int)
    ap.add_argument('--relay', type=int)
    ap.add_argument('--relay-range', type=int, nargs=2)
    ap.add_argument('--require-relay', action='store_true')
    ap.add_argument('--drop', action='store_true')
    ap.add_argument('--drop-only', type=int, action='append', default=[])
    ap.add_argument('--require-drop', action='store_true')
    ap.add_argument('--trees', action='store_true')
    ap.add_argument('--promote', type=int)
    ap.add_argument('--edge', type=int, nargs=2, action='append', default=[])
    ap.add_argument('--blocks', type=int, nargs='+', action='append', default=[])
    ap.add_argument('--color', type=int, nargs=3, action='append', default=[])
    ap.add_argument('--relay-fanout', type=int, default=0)
    ap.add_argument('--frontier', type=int, nargs=3)
    ap.add_argument('--axis', type=int, nargs='+', action='append', default=[])
    ap.add_argument('--active', type=int, nargs=2)
    ap.add_argument('--different-tier', type=int, default=0)
    ap.add_argument('--preserve', choices=['copies', 'arithmetic'])
    ap.add_argument('--probing', type=int, default=2)
    ap.add_argument('--linearization', type=int, default=1)
    ap.add_argument('--log', action='store_true')
    ap.add_argument('--symmetry', type=int, default=2)
    main(ap.parse_args())

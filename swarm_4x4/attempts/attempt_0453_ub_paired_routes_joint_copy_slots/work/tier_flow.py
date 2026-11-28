"""Exact time-indexed copy routing on a fixed arithmetic trace."""
import argparse
from bisect import bisect_right
import json
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model


def parse(path):
    lines = Path(path).read_text().splitlines()
    inputs = [int(x) for x in lines[0].split(',')]
    mem = dict(zip(inputs, range(len(inputs))))
    address = list(inputs)
    root = list(range(len(inputs)))
    events = {}
    arithmetic = 0
    slot = 0
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *src = map(int, args.split(','))
        if op != 'copy' and len(src) == 1:
            src.insert(0, dst)
        operands = [mem[a] for a in src]
        if op == 'copy':
            slot += 1
            tick = 16 * arithmetic + 2 * slot
            semantic = root[operands[0]]
        else:
            semantic = len(inputs) + arithmetic
            arithmetic += 1
            tick = 16 * arithmetic
            slot = 0
        mem[dst] = len(root)
        events[tick] = (op, len(root), operands)
        root.append(semantic)
        address.append(dst)
    exit_tick = 16 * (arithmetic + 1)
    events[exit_tick] = ('exit', None, [mem[int(a)] for a in lines[-1].split(',')])
    return events, root, [1 + isqrt(a - 1) for a in address], exit_tick


def color(events, tiers):
    """Drop operands after their last read and reuse freed slots for writes."""
    last = {}
    for tick, (_, _, operands) in events.items():
        for replica in operands:
            last[replica] = tick
    free = {t: set(range((t - 1)**2 + 1, t**2 + 1)) for t in range(1, 8)}
    addr = {}

    def allocate(replica):
        choices = free[tiers[replica]]
        addr[replica] = min(choices)
        choices.remove(addr[replica])

    for i in range(32):
        allocate(i)
    lines = [','.join(str(addr[i]) for i in range(32))]
    for tick, (op, dest, operands) in sorted(events.items()):
        reads = [addr[i] for i in operands]
        if op == 'exit':
            lines.append(','.join(map(str, reads)))
            break
        for i in set(operands):
            if last[i] == tick:
                free[tiers[i]].add(addr[i])
        allocate(dest)
        lines.append(f"{op} {','.join(map(str, [addr[dest], *reads]))}")
        if dest not in last:
            free[tiers[dest]].add(addr[dest])
    return '\n'.join(lines) + '\n'


def signature(events, root):
    return [(op, tuple(root[i] for i in operands))
            for op, _, operands in events.values() if op != 'copy']


def solve(args):
    events, roots, tiers, exit_tick = parse(args.control)
    selected = set(args.roots)
    release = set(args.release) - selected
    copies = {s: [] for s in selected}
    birth = dict.fromkeys(range(32), 0)
    reads = defaultdict(list)
    consumers = defaultdict(list)
    retired = set()
    for tick, (op, dest, operands) in events.items():
        if dest is not None:
            birth[dest] = tick
        for i, operand in enumerate(operands):
            reads[operand].append(tick)
            if op != 'copy':
                consumers[roots[operand]].append((tick, i, operand))
        if op == 'copy' and roots[dest] in selected:
            copies[roots[dest]].append((tick, dest, operands[0]))
            retired.add(tick)

    slots = {16*g + s for g in range(args.window[0], args.window[1]+1)
             for s in range(1, args.width+1)}
    slots = (slots - events.keys()) | retired
    timeline = sorted({0} | events.keys() | slots)
    forks = {row[0]: row[1:] for row in args.force}
    assert len(forks) == len(args.force)
    for root, (first, second, tier1, tier2) in forks.items():
        assert root in selected and first < second and tier1 != tier2
        assert {16*(first+1), 16*(second+1)} <= {t for t, _, _ in consumers[root]}

    captures = {row[0]: row[1:] for row in args.short_capture}
    assert len(captures) == len(args.short_capture)
    for root, (first, second, _) in captures.items():
        assert root in selected and first < second
        assert {16*(first+1), 16*(second+1)} <= {t for t, _, _ in consumers[root]}

    model = cp_model.CpModel()
    occupancy = defaultdict(list)
    root_occupancy = defaultdict(list)
    pin_reads = {(r, 16*(i+1)): t for r, i, t in args.read_tier}
    pin_births = dict(args.birth_tier)
    fixed_slots = Counter()
    initial = {}
    production = {}
    charge = defaultdict(list)
    copies_taken = {}
    arithmetic_takes = {}
    copy_picks = {}

    for i, r in enumerate(roots):
        if r in selected:
            continue
        end = max(reads[i])
        if r in release:
            choices = {t: model.new_bool_var(f'fixed_{i}_{t}') for t in range(1, 8)}
            model.add_exactly_one(choices.values())
            for t, use in choices.items():
                model.add_hint(use, t == tiers[i])
                charge[r].append(len(reads[i]) * t * use)
                for tick in timeline:
                    if birth[i] <= tick < end:
                        occupancy[tick, t].append(use)
                        root_occupancy[r, tick, t].append(use)
            initial[i] = choices
        else:
            charge[r].append(len(reads[i]) * tiers[i])
            for tick in timeline:
                if birth[i] <= tick < end:
                    fixed_slots[tick, tiers[i]] += 1
                    root_occupancy[r, tick, tiers[i]].append(1)

    for r in sorted(selected):
        fork = forks.get(r)
        if fork:
            first, second, first_tier, second_tier = fork
            first, second = 16*(first+1), 16*(second+1)
        capture = captures.get(r)
        if capture:
            begin_read, end_read, capture_tier = capture
            begin_read, end_read = 16*(begin_read+1), 16*(end_read+1)
        own = next(i for i, root in enumerate(roots) if root == r)
        start = birth[own]
        last = max(tick for tick, _, _ in consumers[r])
        uses_at = defaultdict(list)
        for tick, index, old_replica in consumers[r]:
            uses_at[tick].append((index, old_replica))
        incumbent_at = {tick: (dest, src) for tick, dest, src in copies[r]}
        members = [own] + [i for _, i, _ in copies[r]]

        allowed = sorted(set(args.tiers) | {tiers[i] for i in members})
        live = {t: model.new_bool_var(f'live_{r}_{start}_{t}') for t in allowed}
        model.add_exactly_one(live.values())
        if r in pin_births:
            model.add(live[pin_births[r]] == 1)
        production[r] = live
        for t, flag in live.items():
            occupancy[start, t].append(flag)
            root_occupancy[r, start, t].append(flag)
            model.add_hint(flag, t == tiers[own])

        moves = []
        capture_births = []
        for tick in timeline:
            if tick <= start:
                continue
            if tick > last:
                break
            takes = defaultdict(list)
            puts = {}
            if tick in slots:
                moving = model.new_bool_var(f'copy_{r}_{tick}')
                copy_picks.setdefault(tick, []).append(moving)
                moves.append(moving)
                incumbent = incumbent_at.get(tick)
                model.add_hint(moving, incumbent is not None)
                source = {}
                for t in allowed:
                    puts[t] = model.new_bool_var(f'put_{r}_{tick}_{t}')
                    source[t] = model.new_bool_var(f'from_{r}_{tick}_{t}')
                    model.add(source[t] <= live[t])
                    model.add(puts[t] + live[t] <= 1)
                    takes[t].append(source[t])
                    charge[r].append(t * source[t])
                    model.add_hint(puts[t], incumbent is not None and tiers[incumbent[0]] == t)
                    model.add_hint(source[t], incumbent is not None and tiers[incumbent[1]] == t)
                model.add(sum(puts.values()) == moving)
                model.add(sum(source.values()) == moving)
                copies_taken[r, tick] = moving, source, puts
                if capture and begin_read - 16 < tick < begin_read:
                    capture_births.append(puts[capture_tier])

            for index, old_replica in uses_at[tick]:
                choices = {}
                for t in allowed:
                    read = model.new_bool_var(f'read_{r}_{tick}_{index}_{t}')
                    choices[t] = read
                    takes[t].append(read)
                    model.add(read <= live[t])
                    charge[r].append(t * read)
                    model.add_hint(read, tiers[old_replica] == t)
                model.add_exactly_one(choices.values())
                arithmetic_takes[tick, index] = choices
                if (r, tick) in pin_reads:
                    model.add(choices[pin_reads[r, tick]] == 1)
                if capture and tick in (begin_read, end_read):
                    model.add(choices[capture_tier] == 1)
                if fork:
                    if tick == first:
                        model.add(choices[first_tier] == 1)
                        model.add(live[second_tier] == 1)
                    if tick == second:
                        model.add(choices[second_tier] == 1)

            if puts or takes or tick == last:
                following = {}
                for t in allowed:
                    after = 0 if tick == last else model.new_bool_var(f'live_{r}_{tick}_{t}')
                    following[t] = after
                    change = live[t] + puts.get(t, 0) - after
                    model.add(change >= 0)
                    model.add(change <= sum(takes[t]))
                    if fork and t == second_tier and first <= tick < second:
                        model.add(after == 1)
                    if capture and t == capture_tier and begin_read <= tick <= end_read:
                        model.add(after == int(tick < end_read))
                    if tick != last:
                        hinted = any(tiers[i] == t and birth[i] <= tick < max(reads[i])
                                     for i in members)
                        model.add_hint(after, hinted)
                live = following
            if tick < last:
                for t in allowed:
                    occupancy[tick, t].append(live[t])
                    root_occupancy[r, tick, t].append(live[t])
        model.add(sum(moves) <= len(copies[r]) + args.extra)
        if capture:
            model.add(sum(capture_births) == 1)

    for moves in copy_picks.values():
        model.add_at_most_one(moves)
    for gap, limit in args.gap_cap:
        fixed = sum(op == 'copy' and tick not in retired and tick//16 == gap
                    for tick, (op, _, _) in events.items())
        movable = [v for tick, moves in copy_picks.items() if tick//16 == gap for v in moves]
        model.add(fixed + sum(movable) <= limit)
    for (tick, tier), lits in occupancy.items():
        model.add(sum(lits) <= 2*tier - 1 - fixed_slots[tick, tier])
    total = sum(sum(row) for row in charge.values())
    rent_excess = {}
    if args.prices:
        data = json.loads(Path(args.prices).read_text())
        scale = data['cost_scale']
        rent = defaultdict(list)
        cap_value = 0
        serial = {r: i for i, r in reversed(list(enumerate(roots)))}
        for cut, tier, price in data['prices']:
            position = 16*((cut+1)//2) - cut%2
            tick = timeline[bisect_right(timeline, position)-1]
            for r in serial:
                rent[r].extend(price*lit for lit in root_occupancy[r, tick, tier])
            capacity = 2*tier-1
            if args.cap == 665:
                model.add(sum(occupancy[tick, tier]) + fixed_slots[tick, tier] == capacity)
            cap_value += price*capacity
        assert sum(data['budgets'].values()) - cap_value == 665*scale
        for r, i in serial.items():
            excess = scale*sum(charge[r])+sum(rent[r])-data['budgets'][str(i)]
            model.add(excess == 0 if args.cap == 665 else excess >= 0)
            rent_excess[r] = excess
        model.add(total >= 665)

    if args.cap is not None:
        model.add(total <= args.cap)
    # Lexicographic objective: score, then total number of selected copies.
    count = sum(v for moves in copy_picks.values() for v in moves)
    model.minimize((1 + sum(len(copies[r]) + args.extra for r in selected)) * total + count)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = args.workers
    solver.parameters.random_seed = 453
    result = solver.solve(model)
    print(solver.status_name(result), 'objective', solver.objective_value,
          'bound', solver.best_objective_bound, 'seconds', round(solver.wall_time, 3), flush=True)
    if result not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return

    def choose(choices):
        return next(t for t, lit in choices.items() if solver.value(lit))

    solved_tiers = dict(enumerate(tiers))
    for i, choices in initial.items():
        solved_tiers[i] = choose(choices)
    held = {}
    for r, choices in production.items():
        if r < 32:
            t = choose(choices)
            solved_tiers[r] = t
            held[r, t] = r

    schedule = {}
    new = len(roots)
    for tick in timeline:
        for r in sorted(selected):
            if (r, tick) not in copies_taken:
                continue
            moving, source, dest = copies_taken[r, tick]
            if solver.value(moving):
                source_tier, dest_tier = choose(source), choose(dest)
                schedule[tick] = ('copy', new, [held[r, source_tier]])
                held[r, dest_tier] = new
                solved_tiers[new] = dest_tier
                print('copy', r, f'{tick // 16}.{tick % 16}', source_tier, '->', dest_tier)
                new += 1
        if tick not in events or tick in retired:
            continue
        op, dest, old_operands = events[tick]
        operands = []
        for j, i in enumerate(old_operands):
            if (tick, j) in arithmetic_takes:
                t = choose(arithmetic_takes[tick, j])
                operands.append(held[roots[i], t])
                print('read', roots[i], (tick//16)-1, t)
            else:
                operands.append(i)
        schedule[tick] = (op, dest, operands)
        if dest is not None and roots[dest] in selected:
            r = roots[dest]
            t = choose(production[r])
            solved_tiers[dest] = t
            held[r, t] = dest

    actual = sum(solved_tiers[i] for _, _, operands in schedule.values() for i in operands)
    assert solver.value(total) == actual
    if rent_excess:
        print('rent excess', {r: solver.value(x) for r, x in rent_excess.items()
                              if solver.value(x)})
    print('score', actual, 'copy_count', sum(op == 'copy' for op, _, _ in schedule.values()))
    Path(args.out).write_text(color(schedule, solved_tiers))
    new_events, new_roots, _, _ = parse(args.out)
    assert signature(events, roots) == signature(new_events, new_roots)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--control', default='work/control.ir')
    p.add_argument('--out', required=True)
    p.add_argument('--roots', type=int, nargs='+', required=True)
    p.add_argument('--release', type=int, nargs='*', default=[])
    p.add_argument('--window', type=int, nargs=2, required=True)
    p.add_argument('--tiers', type=int, nargs='+', default=range(1, 8))
    p.add_argument('--force', type=int, nargs=5, action='append', default=[], metavar=('ROOT','READ1','READ2','TIER1','TIER2'))
    p.add_argument('--short-capture', type=int, nargs=4, action='append', default=[])
    p.add_argument('--read-tier', type=int, nargs=3, action='append', default=[])
    p.add_argument('--birth-tier', type=int, nargs=2, action='append', default=[])
    p.add_argument('--extra', type=int, default=1)
    p.add_argument('--width', type=int, default=3)
    p.add_argument('--seconds', type=float, default=20)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--cap', type=int)
    p.add_argument('--prices')
    p.add_argument('--gap-cap', type=int, nargs=2, action='append', default=[])
    solve(p.parse_args())

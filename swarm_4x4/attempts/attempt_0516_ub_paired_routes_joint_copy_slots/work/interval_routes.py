"""Joint routing of a bounded set of replicas by optional live intervals."""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from ortools.sat.python import cp_model

from ir_tools import color, parse, signature


def solve(args):
    events, roots, tiers, _ = parse(args.control)
    allowed_gaps = json.loads(Path(args.gaps).read_text()) if args.gaps else None
    birth = dict.fromkeys(range(32), 0)
    uses = defaultdict(list)
    fixed, copies, demand = {}, defaultdict(list), defaultdict(list)
    selected = set(args.roots)
    for tick, (op, dst, operands) in events.items():
        if dst is not None:
            birth[dst] = tick
        for i, src in enumerate(operands):
            uses[src].append(tick)
            if op != 'copy':
                demand[roots[src]].append((tick, i))
        if op == 'copy' and roots[dst] in selected:
            copies[roots[dst]].append(dst)
        else:
            fixed[tick] = (op, dst, list(operands))
    plan = None
    if args.mask_plan:
        from price_face import transition
        masks = {tuple(map(int, key.split(':'))): value
                 for key, value in json.loads(Path(args.mask_plan).read_text()).items()}
        plan = defaultdict(dict)
        for (r, cut), after in masks.items():
            if cut % 2 and (r, cut-1) in masks:
                count = transition(masks[r, cut-1], after)[1]
                if count:
                    plan[r][(cut-1)//2] = count
        for r, read in demand.items():
            for tick, _ in read:
                mask = masks[r, 2*(tick//16)-1]
                args.read_tier.append((r, tick//16, (mask & -mask).bit_length()))
        incumbent = defaultdict(dict)
        for tick, (op, dst, _) in events.items():
            if op == 'copy':
                group = incumbent[roots[dst]]
                group[tick//16] = group.get(tick//16, 0) + 1
        assert all(plan[r] == incumbent[r] for r in set(roots) - selected)

    removed = {i for row in copies.values() for i in row}
    m = cp_model.CpModel()
    live = defaultdict(list)
    moving = []
    charge = defaultdict(list)
    by_tier = defaultdict(list)
    r_count = defaultdict(int)
    for i, r in enumerate(roots):
        if r in selected:
            continue
        b, e = birth[i], max(uses[i])
        choices = [tiers[i]] if r not in args.release else range(1, 8)
        if plan is not None:
            for root, op_idx, tier in args.read_tier:
                if root == r and any(tick == op_idx*16 and i in operands
                                     for tick, (op, _, operands) in fixed.items() if op != 'copy'):
                    choices = [t for t in choices if t == tier]
        lits = []
        for t in choices:
            take = m.new_bool_var(f'fixed_{i}_{t}') if r in args.release else True
            lits.append(take)
            live[t].append(m.new_optional_fixed_size_interval_var(b, e-b, take, f'f{i}_{t}'))
            charge[r].append(t * len(uses[i]) * take)
            by_tier[t].append((r, b, e, take))
            if r in args.release:
                m.add_hint(take, t == tiers[i])
        if r in args.release:
            m.add_exactly_one(lits)
            r_count[i] = tuple(zip(choices, lits))

    serial = {r: i for i, r in reversed(list(enumerate(roots)))}
    nodes, routes, readers = {}, {}, {}
    overlap_rewards = {}
    for r in sorted(selected):
        orig = serial[r]
        start, last = birth[orig], max(tick for tick, _ in demand[r])
        slots = sorted(
            ({16*g+s for g in range(args.window[0], args.window[1]+1)
              for s in range(1, 1 + args.width)} | {birth[i] for i in copies[r]})
            - fixed.keys()
        )
        slots = [t for t in slots if start < t < last and
                 (allowed_gaps is None or t//16 in allowed_gaps.get(str(r), []))]
        if plan is not None:
            slots = [tick for tick in slots if tick//16 in plan[r]]
            count = sum(plan[r].values())
        else:
            count = len(copies[r]) + args.extra if slots else 0
        placements = defaultdict(list)
        ids = [orig] + list(range(len(roots)+r*16, len(roots)+r*16+count))
        for j, i in enumerate(ids):
            present = m.new_bool_var(f'used_{i}')
            if j:
                b = m.new_int_var_from_domain(cp_model.Domain.from_values([0, *slots]), f'b{i}')
                m.add(b == 0).only_enforce_if(~present)
                m.add(b > start).only_enforce_if(present)
                previous, _, _, prev_present = nodes[ids[j-1]]
                m.add(b > previous).only_enforce_if(present)
                m.add_implication(present, prev_present)
                moving.append(m.new_optional_fixed_size_interval_var(b, 1, present, f'm{i}'))
                if plan is not None:
                    for gap in plan[r]:
                        take_gap = m.new_bool_var(f'copy_{i}_at_{gap}')
                        placements[gap].append(take_gap)
                        m.add(b >= 16*gap+1).only_enforce_if(take_gap)
                        m.add(b <= 16*gap+15).only_enforce_if(take_gap)
                    m.add(sum(row[-1] for row in placements.values()) == present)
            else:
                b = start
                m.add(present == 1)
            e = m.new_int_var(0, last, f'e{i}')
            t = m.new_int_var(0, 7, f't{i}')
            length = m.new_int_var(0, last, f'length{i}')
            m.add(e == b + length)
            m.add(length > 0).only_enforce_if(present)
            ts = []
            for k in range(1, 8):
                take = m.new_bool_var(f'is_{i}_{k}')
                ts.append(take)
                live[k].append(m.new_optional_interval_var(b, length, e, take, f'l{i}_{k}'))
                by_tier[k].append((r, b, e, take))
            m.add(sum(ts) == present)
            m.add(t == sum(k * lit for k, lit in enumerate(ts, 1)))
            nodes[i] = b, e, t, present
        if plan is not None:
            for gap, n in plan[r].items():
                m.add(sum(placements[gap]) == n)
        outgoing = defaultdict(list)

        def choose(key, when, parents, required):
            picks = {}
            for i in parents:
                b, _, t, used = nodes[i]
                pick = m.new_bool_var(f'from_{i}_{key}')
                picks[i] = pick
                m.add_implication(pick, used)
                m.add(b < when).only_enforce_if(pick)
                end_read = m.new_int_var(0, last, f'date_{i}_{key}')
                m.add(end_read == when).only_enforce_if(pick)
                m.add(end_read == 0).only_enforce_if(~pick)
                outgoing[i].append(end_read)
                cost = m.new_int_var(0, 7, f'cost_{i}_{key}')
                m.add(cost == t).only_enforce_if(pick)
                m.add(cost == 0).only_enforce_if(~pick)
                charge[r].append(cost)
            m.add(sum(picks.values()) == required)
            return picks

        for j, i in enumerate(ids[1:], 1):
            b, _, _, present = nodes[i]
            routes[i] = choose(f'copy{i}', b, ids[:j], present)
        for tick, pos in demand[r]:
            readers[r, tick, pos] = choose(f'read{tick}_{pos}', tick, ids, True)
        for i in ids:
            m.add_max_equality(nodes[i][1], outgoing[i])
        for root, op, tier in args.read_tier:
            if root == r:
                tick = 16 * op
                for (q, t, _), picks in readers.items():
                    if q == r and t == tick:
                        for i, pick in picks.items():
                            m.add(nodes[i][2] == tier).only_enforce_if(pick)
        for root, first, later in args.overlap:
            if root == r:
                (early,) = [p for (q, t, _), p in readers.items() if q == r and t == 16*first]
                (late,) = [p for (q, t, _), p in readers.items() if q == r and t == 16*later]
                for i in ids:
                    m.add(early[i] + late[i] <= 1)
                    m.add(nodes[i][0] < 16*first).only_enforce_if(late[i])
        if r in args.seek_overlap:
            gain = m.new_bool_var(f'overlap{r}')
            witnesses = []
            for (first, early_pos), (later, late_pos) in combinations(demand[r], 2):
                if first == later:
                    continue
                witness = m.new_bool_var(f'overlap_{r}_{first}_{later}')
                witnesses.append(witness)
                early, late = readers[r, first, early_pos], readers[r, later, late_pos]
                for i in ids:
                    m.add(early[i] + late[i] <= 1).only_enforce_if(witness)
                    m.add(nodes[i][0] < first).only_enforce_if([witness, late[i]])
            m.add(sum(witnesses) == gain)
            overlap_rewards[r] = gain
        if args.hint:
            for j, i in enumerate(ids):
                b, e, t, active = nodes[i]
                old = orig if not j else (copies[r][j-1] if j <= len(copies[r]) else None)
                m.add_hint(active, old is not None)
                if j:
                    m.add_hint(b, birth[old] if old is not None else 0)
                m.add_hint(e, max(uses[old]) if old is not None else 0)
                m.add_hint(t, tiers[old] if old is not None else 0)

    for t, intervals in live.items():
        capacity = max(0, min(2*t-1, args.max_address-(t-1)**2))
        m.add_cumulative(intervals, [1]*len(intervals), capacity)
    m.add_no_overlap(moving)
    if args.prices:
        price_data = json.loads(Path(args.prices).read_text())
        rents = defaultdict(list)
        cap_price = 0
        for cut, tier, price in price_data['prices']:
            tick = 16*((cut+1)//2) - cut%2
            occupants = []
            for j, (r, b, e, tier_taken) in enumerate(by_tier[tier]):
                if ((isinstance(b, int) and b > tick) or
                        (isinstance(e, int) and e <= tick)):
                    continue
                if isinstance(b, int) and isinstance(e, int):
                    occupying = tier_taken
                else:
                    born = m.new_bool_var(f'born_{cut}_{tier}_{j}')
                    alive = m.new_bool_var(f'alive_{cut}_{tier}_{j}')
                    occupying = m.new_bool_var(f'occupancy_{cut}_{tier}_{j}')
                    m.add(b <= tick).only_enforce_if(born)
                    m.add(b > tick).only_enforce_if(~born)
                    m.add(e > tick).only_enforce_if(alive)
                    m.add(e <= tick).only_enforce_if(~alive)
                    m.add_min_equality(occupying, [born, alive, tier_taken])
                rents[r].append(price * occupying)
                occupants.append(occupying)
            cap_price += price*(2*tier-1)
            if args.cap <= 665:
                m.add(sum(occupants) == 2*tier-1)
        scale = price_data['cost_scale']
        assert sum(price_data['budgets'].values()) - cap_price == 665*scale
        for r, index in serial.items():
            priced = scale*sum(charge[r])+sum(rents[r])
            budget = price_data['budgets'][str(index)]
            m.add(priced >= budget)
            if args.cap <= 665:
                m.add(priced == budget)

    total = sum(map(sum, charge.values()))
    count = sum(nodes[i][3] for i in routes)
    m.add(total <= args.cap)
    if args.copy_cap is not None:
        m.add(count + sum(op == 'copy' for op, _, _ in fixed.values()) <= args.copy_cap)
    base = len(routes)+1
    m.minimize((len(overlap_rewards)+1)*base*total
               - base*sum(overlap_rewards.values()) + count)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = args.workers
    solver.parameters.random_seed = 516
    status = solver.solve(m)
    print(solver.status_name(status), 'bound', solver.best_objective_bound,
          'time', round(solver.wall_time, 3), flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return
    get = solver.value
    if overlap_rewards:
        print('rewarded overlaps', [r for r, gain in overlap_rewards.items() if get(gain)], flush=True)
    chosen_tiers = {i: t for i, t in enumerate(tiers) if i not in removed}
    for i, choices in r_count.items():
        chosen_tiers[i] = next(t for t, take in choices if get(take))
    for i, (b, e, t, active) in nodes.items():
        if not get(active):
            continue
        chosen_tiers[i] = get(t)
        if i in routes:
            (source,) = [s for s, pick in routes[i].items() if get(pick)]
            fixed[get(b)] = ('copy', i, [source])
    for (r, tick, pos), picks in readers.items():
        (fixed[tick][2][pos],) = [i for i, pick in picks.items() if get(pick)]
    ir = color(fixed, chosen_tiers)
    Path(args.out).write_text(ir)
    emitted, labels, physical_tiers, _ = parse(args.out)
    assert signature(events, roots) == signature(emitted, labels)
    score = sum(physical_tiers[i] for _, _, ops in emitted.values() for i in ops)
    assert score == get(total)
    charges = defaultdict(int)
    for op, _, operands in emitted.values():
        charges[op] += sum(physical_tiers[i] for i in operands)
    print('score', score, 'copies', sum(op == 'copy' for op, _, _ in emitted.values()),
          'charges', dict(charges), flush=True)
    for (r, tick, pos), picks in readers.items():
        (i,) = [i for i, pick in picks.items() if get(pick)]
        b, e, t, _ = nodes[i]
        print('read', r, tick//16, 'replica', i, 'tier', get(t), 'live', get(b), get(e))


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--control', default='work/control.ir')
    p.add_argument('--out', required=True)
    p.add_argument('--roots', nargs='+', type=int, required=True)
    p.add_argument('--release', nargs='*', type=int, default=[])
    p.add_argument('--window', nargs=2, type=int, required=True)
    p.add_argument('--overlap', nargs=3, type=int, action='append', default=[])
    p.add_argument('--read-tier', nargs=3, type=int, action='append', default=[])
    p.add_argument('--width', type=int, default=4)
    p.add_argument('--extra', type=int, default=1)
    p.add_argument('--cap', type=int, default=665)
    p.add_argument('--seconds', type=int, default=20)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--prices')
    p.add_argument('--hint', action='store_true')
    p.add_argument('--gaps')
    p.add_argument('--mask-plan')
    p.add_argument('--copy-cap', type=int)
    p.add_argument('--seek-overlap', nargs='*', type=int, default=[])
    p.add_argument('--max-address', type=int, default=49)
    solve(p.parse_args())

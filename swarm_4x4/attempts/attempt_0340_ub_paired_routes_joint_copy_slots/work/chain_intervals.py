"""CP-SAT replica intervals on a fixed arithmetic trace, with ordered copy subslots."""
import argparse
import json
from collections import defaultdict
from dataclasses import dataclass, field
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model


@dataclass
class Replica:
    root: int
    birth: int
    address: int
    reads: list = field(default_factory=list)

    @property
    def tier(self):
        return 1 + isqrt(self.address - 1)


def parse(path):
    lines = Path(path).read_text().splitlines()
    inputs = list(map(int, lines[0].split(',')))
    mem = dict(zip(inputs, range(32)))
    replicas = [Replica(i, 0, addr) for i, addr in enumerate(inputs)]
    arithmetic = []
    copies = []
    gap_counts = defaultdict(int)
    for line in lines[1:-1]:
        op, fields = line.split()
        dst, *src = map(int, fields.split(','))
        if op != 'copy' and len(src) == 1:
            src.insert(0, dst)
        src = [mem[addr] for addr in src]
        gap = len(arithmetic)
        new = len(replicas)
        if op == 'copy':
            gap_counts[gap] += 1
            tick = 16 * gap + 2 * gap_counts[gap]
            root = replicas[src[0]].root
            copies.append((tick, new, src[0]))
        else:
            tick = 16 * (gap + 1)
            root = 32 + gap
            arithmetic.append((tick, op, new, src))
        assert tick % 16 != 0 or op != 'copy'
        for operand in src:
            replicas[operand].reads.append(tick)
        replicas.append(Replica(root, tick, dst))
        mem[dst] = new
    out = [mem[int(addr)] for addr in lines[-1].split(',')]
    exit_tick = 16 * (len(arithmetic) + 1)
    for operand in out:
        replicas[operand].reads.append(exit_tick)
    return replicas, arithmetic, copies, out, exit_tick


def add_dual_constraints(model, dual, serial, root_replicas, root_charge,
                         births, ends, tier_literals):
    """At a 665 cutoff each semantic root must attain its replayed dual budget."""
    rents = defaultdict(list)
    prices = {(cut, tier): price for cut, tier, price in dual['prices']}
    roots = {i: root for root, i in serial.items()}
    for cut_key, masks in dual['allowed'].items():
        i, cut = map(int, cut_key.split(','))
        root = roots[i]
        # Odd cuts are immediately before arithmetic, even cuts immediately after.
        time = 16 * ((cut + 1) // 2) - (cut % 2)
        live_by_tier = defaultdict(list)
        for replica in root_replicas[root]:
            born, end = births[replica], ends[replica]
            if isinstance(born, int) and born > time:
                continue
            if isinstance(end, int) and end <= time:
                continue
            checks = []
            if not isinstance(born, int):
                started = model.new_bool_var(f'started_{replica}_{cut}')
                model.add(born <= time).only_enforce_if(started)
                model.add(born > time).only_enforce_if(~started)
                checks.append(started)
            if not isinstance(end, int):
                survives = model.new_bool_var(f'survives_{replica}_{cut}')
                model.add(end > time).only_enforce_if(survives)
                model.add(end <= time).only_enforce_if(~survives)
                checks.append(survives)
            for tier, lit in tier_literals[replica].items():
                members = checks + ([] if isinstance(lit, int) else [lit])
                if len(members) > 1:
                    both = model.new_bool_var(f'occupy_{replica}_{cut}_{tier}')
                    model.add_bool_and(members).only_enforce_if(both)
                    model.add_bool_or(~member for member in members).only_enforce_if(~both)
                else:
                    both = members[0] if members else 1
                live_by_tier[tier].append(both)
                rent = prices.get((cut, tier), 0)
                if rent:
                    rents[root].append(rent * both)
        occupied = []
        fixed_mask = 0
        for tier, lits in sorted(live_by_tier.items()):
            if any(isinstance(lit, int) for lit in lits):
                fixed_mask |= 1 << (tier - 1)
                continue
            live = lits[0]
            if len(lits) > 1:
                live = model.new_bool_var(f'mask_{root}_{cut}_{tier}')
                model.add_max_equality(live, lits)
            occupied.append((tier, live))
        possible = fixed_mask | sum(1 << (tier - 1) for tier, _ in occupied)
        rows = [
            [int(bool(mask & (1 << (tier - 1)))) for tier, _ in occupied]
            for mask in masks if (mask & fixed_mask) == fixed_mask and (mask & possible) == mask
        ]
        if not rows:
            model.add_bool_or([])
        elif occupied:
            model.add_allowed_assignments([lit for _, lit in occupied], rows)
    for i, budget in dual['budgets'].items():
        root = roots[int(i)]
        model.add(dual['cost_scale'] * sum(root_charge[root]) + sum(rents[root]) == budget)


def solve(args):
    base, arithmetic, copies, outputs, exit_tick = parse(args.control)
    selected = set(args.roots)
    serial = {r.root: i for i, r in reversed(list(enumerate(base)))}
    groups = defaultdict(list)
    frozen = []
    for tick, i, parent in copies:
        if base[i].root in selected:
            groups[base[i].root].append((i, tick, parent))
        else:
            frozen.append((tick, i, parent))
    uses = defaultdict(list)
    for tick, _, _, operands in arithmetic:
        for k, i in enumerate(operands):
            uses[base[i].root].append((tick, k, i))
    for k, i in enumerate(outputs):
        uses[base[i].root].append((exit_tick, k, i))

    dual = json.loads(Path(args.dual).read_text()) if args.dual else None
    assert not dual or args.cap <= 665
    assert not args.tight_gaps or dual
    tight_gaps = json.loads(Path(args.tight_gaps).read_text()) if args.tight_gaps else None
    model = cp_model.CpModel()
    true = model.new_constant(1)
    tier_intervals = defaultdict(list)
    births = {}
    ends = {}
    tiers = {}
    tier_literals = {}
    root_replicas = defaultdict(list)
    root_charge = defaultdict(list)
    flags = {}
    all_replicas = set()
    hinted = set()

    def hint(var, value):
        if not isinstance(var, int) and var.index not in hinted:
            model.add_hint(var, int(value))
            hinted.add(var.index)

    def allocate(root, key, birth, end, present, incumbent, recolor):
        births[key], ends[key], flags[key] = birth, end, present
        all_replicas.add(key)
        root_replicas[root].append(key)
        span = end - birth
        if not isinstance(span, int):
            length = model.new_int_var(0, exit_tick, f'span_{key}')
            model.add(length == span)
            span = length
        if recolor:
            chosen = []
            tier = model.new_int_var(0, 7, f'tier_{key}')
            for t in range(1, 8):
                lit = model.new_bool_var(f'tier_{key}_{t}')
                chosen.append(lit)
                tier_intervals[t].append(
                    model.new_optional_interval_var(birth, span, end, lit, f'live_{key}_{t}')
                )
                hint(lit, incumbent == t)
            tier_literals[key] = dict(enumerate(chosen, 1))
            model.add(sum(chosen) == present)
            model.add(tier == sum(t * lit for t, lit in enumerate(chosen, 1)))
            hint(tier, incumbent)
        else:
            tier = incumbent
            tier_literals[key] = {tier: 1}
            tier_intervals[tier].append(model.new_interval_var(birth, span, end, f'fixed_{key}'))
        tiers[key] = tier

    for i, replica in enumerate(base):
        if replica.root not in selected:
            allocate(replica.root, i, replica.birth, max(replica.reads), true, replica.tier,
                     args.recolor or replica.root in args.free_tiers)
            root_charge[replica.root].append(len(replica.reads) * tiers[i])

    frozen_times = {tick for tick, _, _ in frozen}
    gap_budget = defaultdict(int)
    if dual:
        gap_budget.update(enumerate(dual['gap_caps']))
        for tick, _, _ in frozen:
            gap_budget[tick // 16] -= 1
    moving = []
    routed = {}
    parent_pick = {}
    replica_root = {}
    coincident = defaultdict(lambda: defaultdict(list))
    if args.coincident_forks:
        first = max(base[serial[root]].birth for root in args.forks)
        last = min(max(t for t, _, _ in uses[root] if t < exit_tick) for root in args.forks)
        cuts = [t for t, *_ in arithmetic if first < t <= last]
    extra_key = len(base)
    for root in sorted(selected):
        r = serial[root]
        original = base[r]
        consumers = uses[root]
        final_read = max(t for t, _, _ in consumers)
        domain = [
            t for t in range(original.birth + 1, final_read)
            if 0 < t % 16 <= args.width and t not in frozen_times
            and args.window[0] <= t // 16 <= args.window[1]
            and (not dual or gap_budget[t // 16] > 0)
            and (tight_gaps is None or str(t // 16) in tight_gaps.get(str(root), {}))
        ]
        incumbent_group = groups[root]
        domain = sorted(set(domain) | {t for _, t, _ in incumbent_group})
        ids = [r]
        for index in range(2 if root == args.chain else len(incumbent_group) + args.extra):
            if not domain:
                break
            key, old_birth, _ = incumbent_group[index] if index < len(incumbent_group) else (
                extra_key, 0, None)
            if key == extra_key:
                extra_key += 1
            ids.append(key)
            present = model.new_bool_var(f'present_{key}')
            birth = model.new_int_var_from_domain(
                cp_model.Domain.from_values([0] + domain), f'birth_{key}')
            model.add(birth > original.birth).only_enforce_if(present)
            model.add(birth == 0).only_enforce_if(~present)
            if len(ids) > 2:
                prev = ids[-2]
                model.add_implication(present, flags[prev])
                model.add(birth > births[prev]).only_enforce_if(present)
            end = model.new_int_var(0, final_read, f'end_{key}')
            allocate(root, key, birth, end, present, base[key].tier if old_birth else 0, True)
            hint(present, bool(old_birth))
            hint(birth, old_birth)
            hint(end, max(base[key].reads) if old_birth else 0)
            moving.append(model.new_optional_fixed_size_interval_var(birth, 1, present, f'op_{key}'))
        end = model.new_int_var(original.birth, final_read, f'end_{r}')
        allocate(root, r, original.birth, end, true, original.tier, True)
        hint(end, max(original.reads))
        read_ends = {i: [births[i]] for i in ids}
        real_reads = defaultdict(list)
        for tick, pos, old in consumers:
            charge = model.new_int_var(1, 7, f'charge_{root}_{tick}_{pos}')
            root_charge[root].append(charge)
            hint(charge, base[old].tier)
            choices = []
            for i in ids:
                pick = model.new_bool_var(f'consumer_{root}_{tick}_{pos}_{i}')
                choices.append((i, pick))
                real_reads[i].append((tick, pick))
                model.add_implication(pick, flags[i])
                model.add(births[i] < tick).only_enforce_if(pick)
                model.add(charge == tiers[i]).only_enforce_if(pick)
                read_ends[i].append(tick * pick)
                hint(pick, i == old)
            model.add_exactly_one(pick for _, pick in choices)
            routed[tick, pos] = choices
        for j, i in enumerate(ids[1:], 1):
            cost = model.new_int_var(0, 7, f'copy_charge_{i}')
            model.add(cost == 0).only_enforce_if(~flags[i])
            root_charge[root].append(cost)
            choices = []
            old_parent = incumbent_group[j-1][2] if j <= len(incumbent_group) else None
            hint(cost, base[old_parent].tier if old_parent is not None else 0)
            for p in ids[:j]:
                pick = model.new_bool_var(f'parent_{i}_{p}')
                choices.append((p, pick))
                hint(pick, old_parent == p)
                model.add_implication(pick, flags[p])
                model.add(births[p] < births[i]).only_enforce_if(pick)
                model.add(cost == tiers[p]).only_enforce_if(pick)
                if args.change_tier:
                    model.add(tiers[i] != tiers[p]).only_enforce_if(pick)
                when = model.new_int_var(0, final_read, f'copy_read_{i}_{p}')
                model.add(when == births[i]).only_enforce_if(pick)
                model.add(when == 0).only_enforce_if(~pick)
                read_ends[p].append(when)
            model.add(sum(lit for _, lit in choices) == flags[i])
            parent_pick[i] = choices
            replica_root[i] = root
        for i in ids:
            model.add_max_equality(ends[i], read_ends[i])
            model.add(ends[i] > births[i]).only_enforce_if(flags[i])

        if root == args.chain:
            original, relay, final = ids
            model.add(flags[relay] == 1)
            model.add(flags[final] == 1)
            picks = dict(parent_pick[final])
            model.add(picks[relay] == 1)
            model.add_all_different([tiers[i] for i in ids])
            if args.descend:
                model.add(tiers[original] > tiers[relay])
                model.add(tiers[relay] > tiers[final])
            before = []
            for tick, pick in real_reads[relay]:
                served = model.new_bool_var(f'relay_served_before_{tick}')
                model.add_implication(served, pick)
                model.add(births[final] > tick).only_enforce_if(served)
                before.append(served)
            model.add_bool_or(before)
            model.add(sum(pick for _, pick in real_reads[final]) >= 2)
            if args.all_served:
                model.add_bool_or(pick for _, pick in real_reads[original])
            if args.partition:
                for (tick, pos, _), location in zip(consumers, args.partition, strict=True):
                    model.add(dict(routed[tick, pos])[ids[location]] == 1)
        if root in args.forks:
            witnesses = []
            for younger in ids[1:]:
                for older in ids[:ids.index(younger)]:
                    fork_cuts = cuts if args.coincident_forks else sorted(
                        {tick for tick, _ in real_reads[older]})
                    for t in fork_cuts:
                        if t == exit_tick:
                            continue
                        a = [lit for tick, lit in real_reads[older] if tick >= t and tick < exit_tick]
                        b = [lit for tick, lit in real_reads[younger] if tick >= t and tick < exit_tick]
                        if not a or not b:
                            continue
                        witness = model.new_bool_var(f'fork_{older}_{younger}_{t}')
                        model.add(births[younger] < t).only_enforce_if(witness)
                        model.add_bool_or(a).only_enforce_if(witness)
                        model.add_bool_or(b).only_enforce_if(witness)
                        witnesses.append(witness)
                        if args.coincident_forks:
                            coincident[t][root].append(witness)
            model.add_bool_or(witnesses)

    if args.coincident_forks:
        shared_cuts = []
        for t, by_root in coincident.items():
            if set(by_root) != set(args.forks):
                continue
            cut = model.new_bool_var(f'common_fork_cut_{t}')
            for witnesses in by_root.values():
                model.add_bool_or(witnesses).only_enforce_if(cut)
            shared_cuts.append(cut)
        model.add_bool_or(shared_cuts)

    if dual:
        add_dual_constraints(model, dual, serial, root_replicas, root_charge,
                             births, ends, tier_literals)

    model.add_no_overlap(moving)
    for t, intervals in tier_intervals.items():
        model.add_cumulative(intervals, [1] * len(intervals), 2 * t - 1)
    total = model.new_int_var(0, args.cap, 'total')
    model.add(total == sum(term for costs in root_charge.values() for term in costs))
    n_copies = sum(flags[i] for i in parent_pick) + len(frozen)
    if args.minimum_copies is not None:
        model.add(n_copies >= args.minimum_copies)
    if args.maximum_copies is not None:
        model.add(n_copies <= args.maximum_copies)
    if args.require_partial_copy:
        model.add_bool_or(flags[i] for i in parent_pick
                          if replica_root[i] >= 32)
    if args.minimize_copies:
        model.minimize((len(parent_pick) + 1) * total + n_copies)
    else:
        model.minimize(total)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_workers = args.workers
    solver.parameters.random_seed = 340

    def emit(get):
        active = [i for i in all_replicas if get(flags[i])]
        address = {}
        for t in range(1, 8):
            slots = dict.fromkeys(range((t - 1) ** 2 + 1, t * t + 1), -1)
            for i in sorted(active, key=lambda i: (get(births[i]), i)):
                if get(tiers[i]) != t:
                    continue
                start = get(births[i])
                a = next(a for a, end in slots.items() if end <= start)
                slots[a] = get(ends[i])
                address[i] = a

        def chosen(options):
            return next(i for i, lit in options if get(lit))

        def source(tick, k, old):
            return chosen(routed[tick, k]) if (tick, k) in routed else old

        events = [(t, 'copy', i, [p]) for t, i, p in frozen]
        events.extend((get(births[i]), 'copy', i, [chosen(parent_pick[i])])
                      for i in active if i in parent_pick)
        events.extend((t, op, i, [source(t, k, p) for k, p in enumerate(operands)])
                      for t, op, i, operands in arithmetic)
        lines = [','.join(str(address[i]) for i in range(32))]
        for _, op, i, parents in sorted(events):
            lines.append(op + ' ' + ','.join(str(address[v]) for v in [i, *parents]))
        lines.append(','.join(str(address[source(exit_tick, k, i)])
                              for k, i in enumerate(outputs)))
        Path(args.output).write_text('\n'.join(lines) + '\n')
        print('emitted', get(total), 'copies', len(events) - len(arithmetic), flush=True)

    class Emit(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            emit(lambda var: var if isinstance(var, int) else self.value(var))

    status = solver.solve(model, Emit())
    print(solver.status_name(status), 'bound', solver.best_objective_bound,
          'wall', solver.wall_time, 'branches', solver.num_branches, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--roots', nargs='+', type=int, required=True)
    parser.add_argument('--chain', type=int, required=True)
    parser.add_argument('--partition', type=int, nargs=4, choices=range(3))
    parser.add_argument('--descend', action='store_true')
    parser.add_argument('--all-served', action='store_true')
    parser.add_argument('--forks', nargs='*', type=int, default=[])
    parser.add_argument('--coincident-forks', action='store_true')
    parser.add_argument('--extra', type=int, default=1)
    parser.add_argument('--width', type=int, default=3)
    parser.add_argument('--cap', type=int, default=665)
    parser.add_argument('--recolor', action='store_true')
    parser.add_argument('--dual')
    parser.add_argument('--tight-gaps')
    parser.add_argument('--free-tiers', nargs='*', type=int, default=[])
    parser.add_argument('--window', nargs=2, type=int, default=[0, 112])
    parser.add_argument('--maximum-copies', type=int)
    parser.add_argument('--require-partial-copy', action='store_true')
    parser.add_argument('--change-tier', action='store_true')
    parser.add_argument('--minimize-copies', action='store_true')
    parser.add_argument('--minimum-copies', type=int)
    parser.add_argument('--seconds', type=float, default=10)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--control', default='work/control.ir')
    parser.add_argument('--output', default='work/probe.ir')
    args = parser.parse_args()
    assert 1 <= args.width < 16
    solve(args)

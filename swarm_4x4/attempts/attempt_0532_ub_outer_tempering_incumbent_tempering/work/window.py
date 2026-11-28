"""Joint CP-SAT scheduling and coloring with fixed-address physical seams."""
import argparse
import json
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model
from score import score_4x4


def read_ir(path):
    lines = Path(path).read_text().splitlines()
    addr = dict(zip(range(-32, 0), map(int, lines[0].split(','))))
    resident = {a: v for v, a in addr.items()}
    code = []
    for v, line in enumerate(lines[1:-1]):
        op, operands = line.split()
        dst, *src = map(int, operands.split(','))
        code.append((op, tuple(resident[a] for a in src)))
        addr[v] = dst
        resident[dst] = v
    outs = [resident[int(a)] for a in lines[-1].split(',')]
    return addr, code, outs


def tier(a):
    return isqrt(a-1)+1


def solve(args):
    addr, code, outs = read_ir(args.input)
    n = len(code)
    left, right = args.left, args.right
    inside = set(range(left, right))
    # The four leaves of each selected reduction are present at the seam
    # or produced by a multiplication within it.
    m = cp_model.CpModel()
    choices = {}
    fixed_edges = defaultdict(list)
    optional_edges = defaultdict(list)
    group_balance = {}
    balance_cases = {}
    for end in args.flex:
        spine = [end]
        while len(spine) < 3:
            predecessors = [v for v in code[spine[-1]][1] if v in inside and code[v][0] == 'add']
            if len(predecessors) != 1:
                break
            spine.append(predecessors[0])
        assert len(spine) >= 2 and set(spine) <= inside
        tail = [next(s for s in code[v][1] if s != prev) for v, prev in zip(spine, spine[1:])]
        leaves = list(code[spine[-1]][1]) + tail
        assert len(set(leaves)) == len(spine) + 1
        for index, v in enumerate(spine[::-1]):
            choices[v] = [(0, leaves), (1, leaves)] if index == 0 else [(0, leaves)]
        for user, producer in zip(spine, spine[1:]):
            fixed_edges[user].append(producer)
        if args.balance and len(spine) == 3:
            final, second, first = spine
            balanced = m.new_bool_var(f'balanced{final}')
            balance_cases[final] = (balanced, first, second)
            group_balance[second] = balanced
            group_balance[final] = ~balanced
            choices[second].append((1, leaves))
            fixed_edges[second].remove(first)
            optional_edges[second].append((first, ~balanced))
            optional_edges[final].append((first, balanced))
    pos = {}
    pmin, pmax = {}, {}
    for v in [*addr, n]:
        if v in inside:
            lo, hi = max(left, v-args.band), min(right-1, v+args.band)
            pos[v] = m.new_int_var(lo, hi, f'p{v}')
            m.add_hint(pos[v], v)
        else:
            lo = hi = (v if v >= 0 else -1) if args.seam != "physical" else max(left-1, min(v, right))
            pos[v] = lo
        pmin[v], pmax[v] = lo, hi
    m.add_all_different([pos[v] for v in sorted(inside)])
    if args.first_balanced is not None:
        selected = args.first_balanced
        for final, (balanced, _, _) in balance_cases.items():
            if final <= selected:
                m.add(balanced == int(final == selected))
    if args.break_symmetry:
        assert args.band >= right-left and args.radius >= 7 and args.changes is None
        assert not args.before and not args.force_tier
        for balanced, first, second in balance_cases.values():
            m.add(pos[first] < pos[second]).only_enforce_if(balanced)
    for clause in args.before:
        a, b = map(int, clause.split(','))
        m.add(pos[a] < pos[b])

    fixed_reads = defaultdict(list)
    dynamic_reads = defaultdict(list)
    operand = {}
    groups = defaultdict(list)
    for v, (_, src) in enumerate(code):
        if v in choices:
            for s in fixed_edges[v]:
                fixed_reads[s].append(v)
            for s, use in optional_edges[v]:
                dynamic_reads[s].append((v, use))
            for index, leaves in choices[v]:
                bits = {}
                for s in leaves:
                    bit = m.new_bool_var(f'use{s}_at{v}_{index}')
                    bits[s] = bit
                    groups[tuple(leaves)].append((s, bit))
                    dynamic_reads[s].append((v, bit))
                if v in group_balance and (index == 1 or not optional_edges[v] or fixed_edges[v]):
                    m.add(sum(bits.values()) == group_balance[v])
                else:
                    m.add_exactly_one(bits.values())
                operand[v, index] = bits
        else:
            for s in src:
                fixed_reads[s].append(v)
    for leaves, terms in groups.items():
        for s in leaves:
            m.add_exactly_one(bit for v, bit in terms if v == s)
    for (v, index), bits in operand.items():
        if index == 0 and (v, 1) in operand:
            order = m.add(sum(i * bits[s] for i, s in enumerate(bits)) <
                          sum(i * operand[v, 1][s] for i, s in enumerate(bits)))
            if v in group_balance:
                order.only_enforce_if(group_balance[v])
    for v in outs:
        fixed_reads[v].append(n)
    boundary = {v for v in addr if v not in inside or any(u >= right for u in fixed_reads[v])}
    pinned = boundary if args.seam == "physical" else set()
    active = {v for v in addr if v < right and (v in inside or dynamic_reads[v] or any(u >= left for u in fixed_reads[v]))}
    if args.seam != "physical":
        active = set(addr)
    # Within a tier, addresses with identical pinned reservations are interchangeable.
    # All addresses touched by a pinned interval are kept as singleton colors.
    singles = {addr[v] for v in pinned & active}
    resources = {-a: [a] for a in sorted(singles)}
    for t in range(1, 8):
        free = sorted(set(range((t-1)**2+1, t*t+1)) - singles)
        if free:
            resources[t] = free
    intervals = defaultdict(list)
    grouped = defaultdict(list)
    baseline = sum(len(fixed_reads[v]) * tier(addr[v]) for v in addr)
    costs = []
    changed_tier = []
    changed_seam = []
    seam_moves = defaultdict(list)
    forced_tier = dict(tuple(map(int, spec.split(","))) for spec in args.force_tier)
    thaw = set(args.thaw) | set(forced_tier)
    colors = {}
    ends = {}
    for v in sorted(active):
        readers = fixed_reads[v]
        variable_readers = dynamic_reads[v]
        destinations = [pos[u] for u in readers if u >= left or args.seam != "physical"]
        for u in readers:
            if v in inside and u in inside:
                m.add(pos[v] < pos[u])
        for u, use in variable_readers:
            m.add(pos[v] < pos[u]).only_enforce_if(use)
            read_time = m.new_int_var(left-1, right-1, f'read_{v}_{u}_{use.index}')
            m.add(read_time == pos[u]).only_enforce_if(use)
            m.add(read_time == left-1).only_enforce_if(~use)
            destinations.append(read_time)
        weight = len(readers) + int(bool(variable_readers))
        assert destinations
        if all(isinstance(x, int) for x in destinations):
            end = max(destinations)
        else:
            end = m.new_int_var(left, n if args.seam != "physical" else right, f'e{v}')
            m.add_max_equality(end, destinations)
        ends[v] = end
        start = pos[v]
        size = m.new_int_var(1, (n+1 if args.seam != "physical" else right-left+1), f'l{v}')
        old = tier(addr[v])
        if v in pinned:
            key = -addr[v]
            intervals[key].append(m.new_interval_var(start, size, end, f'I{v}'))
            colors[v] = {key: None}
            baseline += (weight-len(readers)) * old
        else:
            baseline -= len(readers) * old
            bits = {}
            for key, pool in resources.items():
                t = tier(pool[0])
                if v in forced_tier and t != forced_tier[v]:
                    continue
                crosses_window = v < right and (v in inside or variable_readers or any(u >= left for u in readers))
                frozen_tier = (args.seam == 'tier' and v in boundary and v not in thaw) or (
                    args.seam == 'active' and not crosses_window)
                if (frozen_tier and t != old) or (not frozen_tier and
                                                 (t > args.max_tier or abs(t-old) > args.radius)):
                    continue
                bit = m.new_bool_var(f'v{v}_in{key}')
                bits[key] = bit
                intervals[key].append(m.new_optional_interval_var(start, size, end, bit, f'I{v}_{key}'))
                costs.append(weight*t*bit)
                if t != old:
                    changed_tier.append(bit)
                    if v in boundary:
                        changed_seam.append(bit)
                        seam_moves[v, t].append(bit)
                m.add_hint(bit, int(addr[v] in pool))
            m.add_exactly_one(bits.values())
            colors[v] = bits
        if args.threshold:
            for t in range(2, 7):
                if v in pinned:
                    if old <= t:
                        grouped[t].append(intervals[-addr[v]][-1])
                    continue
                cheap = [b for key, b in colors[v].items() if tier(resources[key][0]) <= t]
                if not cheap:
                    continue
                if len(cheap) == len(colors[v]):
                    iv = m.new_interval_var(start, size, end, f'any_{v}_{t}')
                else:
                    selected = m.new_bool_var(f'cheap_{v}_{t}')
                    m.add(selected == sum(cheap))
                    iv = m.new_optional_interval_var(start, size, end, selected, f'cheapI_{v}_{t}')
                grouped[t].append(iv)
    for balanced, first, second in balance_cases.values():
        tier_one = []
        for v in (first, second):
            tier_one.extend(bit for key, bit in colors[v].items()
                            if tier(resources[key][0]) == 1)
        if len(tier_one) > 1 and all(bit is not None for bit in tier_one):
            m.add(sum(tier_one) <= 1).only_enforce_if(balanced)
    for t, ivs in grouped.items():
        m.add_cumulative(ivs, [1]*len(ivs), t*t)
    for key, ivs in intervals.items():
        capacity = len(resources[key])
        if capacity == 1:
            m.add_no_overlap(ivs)
        else:
            m.add_cumulative(ivs, [1]*len(ivs), capacity)
    if args.cliques:
        # A value must be live after every instruction known to be after its
        # definition and strictly before at least one mandatory use.
        must_precede = {v: set() for v in [*addr, n]}
        for v, uses in fixed_reads.items():
            must_precede[v].update(uses)
        for clause in args.before:
            a, b = map(int, clause.split(','))
            must_precede[a].add(b)
        for v in must_precede:
            must_precede[v].update(u for u in must_precede if pmax[v] < pmin[u])
        for mid in must_precede:
            for v in must_precede:
                if mid in must_precede[v]:
                    must_precede[v].update(must_precede[mid])
        for v in sorted(active):
            for u in fixed_reads[v]:
                if not isinstance(pos[u], int):
                    m.add(pos[v] < pos[u])
        cohorts = set()
        for mid in range(left, right):
            cohort = frozenset(v for v in active
                               if (v == mid or mid in must_precede[v])
                               and any(u in must_precede[mid] for u in fixed_reads[v]))
            if cohort:
                cohorts.add(cohort)
            past = frozenset(v for v in active if v == mid or mid in must_precede[v])
            for other in range(mid+1, right):
                if other not in must_precede[mid]:
                    continue
                cohort = frozenset(v for v in past
                                   if any(u == other or u in must_precede[other] for u in fixed_reads[v]))
                if cohort:
                    cohorts.add(cohort)
        for user in range(left, right):
            src = code[user][1] if user not in choices else fixed_edges[user]
            if src and all(v in active for v in src):
                cohorts.add(frozenset(src))
        maximal = []
        for clique in sorted(cohorts, key=lambda xs: (-len(xs), tuple(sorted(xs)))):
            if not any(clique <= larger for larger in maximal):
                maximal.append(clique)
        for clique in maximal:
            keys = {key for v in clique for key in colors[v]}
            for key in keys:
                pins = sum(colors[v].get(key, False) is None for v in clique)
                terms = [colors[v][key] for v in clique if key in colors[v] and colors[v][key] is not None]
                if len(terms) + pins > len(resources[key]):
                    m.add(sum(terms) <= len(resources[key])-pins)
    if args.exclude_signatures:
        for signature in json.loads(Path(args.exclude_signatures).read_text()):
            selected = {tuple(pair) for pair in signature}
            missing = [1 - sum(bits) for move, bits in seam_moves.items() if move in selected]
            present = [sum(bits) for move, bits in seam_moves.items() if move not in selected]
            m.add(sum(missing + present) >= 1)
    if args.different_seam:
        m.add(sum(changed_seam) >= args.different_seam)
    if args.changes is not None:
        m.add(sum(changed_tier) <= args.changes)
    obj = sum(costs) + baseline
    m.add(obj <= args.cap)
    m.minimize(obj)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = args.workers
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.random_seed = 532
    solver.parameters.log_search_progress = args.verbose

    class Export(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            ordering = sorted(inside, key=lambda v: self.value(pos[v]))
            assigned = addr.copy()
            for key in intervals:
                pool = resources[key]
                dead_at = dict.fromkeys(pool, left-1 if args.seam == "physical" else -1)
                values = [v for v, options in colors.items() if key in options and
                          (options[key] is None or self.value(options[key]))]
                for v in sorted(values, key=lambda v: self.value(pos[v])):
                    a = next(a for a in pool if dead_at[a] <= self.value(pos[v]))
                    dead_at[a] = self.value(ends[v])
                    assigned[v] = a
            lines = [','.join(str(assigned[v]) for v in range(-32, 0))]
            for v in [*range(left), *ordering, *range(right, n)]:
                op, src = code[v]
                if v in choices:
                    src = (*fixed_edges[v], *(s for s, use in optional_edges[v] if self.value(use)),
                           *(s for index, _ in choices[v] for s, bit in operand[v, index].items()
                             if self.value(bit)))
                    assert len(src) == 2
                lines.append(op+' '+','.join(str(assigned[s]) for s in (v,*src)))
            lines.append(','.join(str(assigned[v]) for v in outs))
            ir = '\n'.join(lines)+'\n'
            score = score_4x4(ir)
            assert score == round(self.objective_value), (score, self.objective_value)
            print('witness', score, 'moved', sum(v != p for p,v in enumerate(ordering,left)),
                  'bound', self.best_objective_bound, flush=True)
            Path(args.output).write_text(ir)
            if args.signature_out:
                signature = [move for move, bits in seam_moves.items()
                             if any(self.value(bit) for bit in bits)]
                Path(args.signature_out).write_text(json.dumps(signature))

    status = solver.solve(m, Export())
    print(solver.status_name(status), 'bound', solver.best_objective_bound,
          'branches', solver.num_branches, 'seconds', solver.wall_time, flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('left', type=int)
    ap.add_argument('right', type=int)
    ap.add_argument('--input', default='work/control.ir')
    ap.add_argument('--output', default='work/window.ir')
    ap.add_argument('--cap', type=int, default=664)
    ap.add_argument('--band', type=int, default=137)
    ap.add_argument('--radius', type=int, default=7)
    ap.add_argument('--max-tier', type=int, default=7)
    ap.add_argument('--seconds', type=float, default=15)
    ap.add_argument('--seam', choices=["physical","tier","active","global"], default="physical")
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--before', action='append', default=[])
    ap.add_argument('--first-balanced', type=int)
    ap.add_argument('--break-symmetry', action='store_true')
    ap.add_argument('--force-tier', action='append', default=[])
    ap.add_argument('--thaw', action='append', type=int, default=[])
    ap.add_argument('--exclude-signatures')
    ap.add_argument('--signature-out')
    ap.add_argument('--different-seam', type=int, default=0)
    ap.add_argument('--changes', type=int)
    ap.add_argument('--cliques', action='store_true')
    ap.add_argument('--threshold', action='store_true')
    ap.add_argument('--balance', action='store_true')
    ap.add_argument('--flex', type=int, action='append', default=[])
    ap.add_argument('--verbose', action='store_true')
    solve(ap.parse_args())

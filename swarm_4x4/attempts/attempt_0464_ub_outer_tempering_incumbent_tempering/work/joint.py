"""Time-indexed joint scheduling and exact per-tier coloring for one suffix."""
import argparse
from collections import defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model
from score import score_4x4


def tier(address):
    return isqrt(address - 1) + 1


def parse(text):
    lines = text.splitlines()
    addr = {i - 32: int(a) for i, a in enumerate(lines[0].split(','))}
    resident = {a: v for v, a in addr.items()}
    code = []
    for v, line in enumerate(lines[1:-1]):
        op, operands = line.split()
        dst, *srcs = map(int, operands.split(','))
        code.append((op, tuple(resident[a] for a in srcs)))
        addr[v] = dst
        resident[dst] = v
    return addr, code, [resident[int(a)] for a in lines[-1].split(',')]


def emit(code, outputs, position, color, addr, resources, reads):
    assigned = {}
    for resource, addresses in resources.items():
        available = dict.fromkeys(addresses, -1)
        ids = [v for v in color if color[v] == resource]
        ids.sort(key=lambda v: (position[v], v))
        for v in ids:
            p = position[v]
            a = min(a for a, free in available.items() if free <= p)
            assigned[v] = a
            available[a] = max(position[u] for u in reads[v])
    assert set(assigned) == set(addr)
    lines = [','.join(str(assigned[v]) for v in range(-32, 0))]
    for v in sorted((v for v in range(len(code)) if v in assigned), key=position.get):
        op, sources = code[v]
        operands = [assigned[x] for x in (v, *sources)]
        lines.append(op + ' ' + ','.join(map(str, operands)))
    lines.append(','.join(str(assigned[v]) for v in outputs))
    return '\n'.join(lines) + '\n'


def solve(args):
    original = Path(args.input).read_text()
    addr, code, outputs = parse(original)
    n = len(code)
    left, right = args.left, min(args.right, n)
    if args.list:
        names = {v: ('A' if v < -16 else 'B') + str((v % 16) // 4) + str(v % 4)
                 for v in range(-32, 0)}
        for v, (op, srcs) in enumerate(code):
            if op == 'copy':
                names[v] = names[srcs[0]]
            elif op == 'mul':
                a, b = sorted(names[s] for s in srcs)
                names[v] = 'C' + a[1] + b[2] + '[' + a[2] + ']'
            else:
                a, b = (names[s] for s in srcs)
                assert a[:3] == b[:3]
                names[v] = a[:3] + '[' + ''.join(sorted(a[4:-1] + b[4:-1])) + ']'
            print(v, addr[v], op, srcs, names[v])
        return
    def check_inner(producer, user):
        assert left <= producer < right and left <= user < right and producer not in outputs
        assert [v for v, (_, src) in enumerate(code) for s in src if s == producer] == [user]

    for a, b, c, first in args.balanced:
        check_inner(a, b)
        check_inner(b, c)
        assert all(code[v][0] == 'add' for v in (a, b, c))
        assert a in code[b][1] and b in code[c][1]
        leaves = (*code[a][1], next(v for v in code[b][1] if v != a),
                  next(v for v in code[c][1] if v != b))
        assert first in leaves[:-1]
        early = (leaves[-1], first)
        late = tuple(v for v in leaves if v not in early)
        assert len(late) == 2
        code[a] = 'add', early
        code[b] = 'add', late
        code[c] = 'add', (a, b)
    for a, b, leaf in args.rotate:
        check_inner(a, b)
        assert code[a][0] == code[b][0] == 'add' and a in code[b][1]
        outer = next(v for v in code[b][1] if v != a)
        first, second = code[a][1]
        assert leaf in (first, second)
        code[a] = 'add', (outer, first if leaf == second else second)
        code[b] = 'add', (a, leaf)

    copy_anchor = None
    if args.stage:
        if right != n:
            raise ValueError('--stage requires a suffix extending to exit')
        copy_anchor, src, *users = args.stage
        assert users and left <= copy_anchor < right and all(left <= u < right for u in users)
        code.append(('copy', (src,)))
        addr[n] = addr[src]
        for u in users:
            op, operands = code[u]
            assert src in operands
            code[u] = op, tuple(n if operand == src else operand for operand in operands)
        n += 1
        right += 1

    for user, old, new in args.reroute:
        op, src = code[user]
        assert old in src
        def root(v):
            while v >= 0 and code[v][0] == 'copy':
                v, = code[v][1]
            return v
        assert root(old) == root(new)
        code[user] = op, tuple(new if v == old else v for v in src)
    for dropped in args.drop:
        assert left <= dropped < right and code[dropped][0] == 'copy' and dropped not in outputs
        assert all(dropped not in src for _, src in code)
        del addr[dropped]
    reads = defaultdict(list)
    for v, (_, sources) in enumerate(code):
        if v not in addr:
            continue
        for s in sources:
            reads[s].append(v)
    for v in outputs:
        reads[v].append(n)
    assert all(reads[v] for v in addr)
    movable = set(range(left, right)) if not args.move else set(args.move)
    movable -= set(args.drop)
    assert movable <= set(range(left, right))
    domains = {v: [v] for v in (*addr, n)}
    for v in movable:
        home = copy_anchor if copy_anchor is not None and v == n - 1 else v
        domains[v] = [i for i in sorted(movable) if abs(home - i) <= args.band]
    if args.split is not None:
        for v in movable - set(args.cross):
            domains[v] = [i for i in domains[v] if (v < args.split) == (i < args.split)]
    if args.cross_only:
        v, cut = args.cross_only
        domains[v] = [i for i in domains[v] if (v < cut) != (i < cut)]
    if args.force:
        for v, pos in args.force:
            domains[v] = [i for i in domains[v] if i == pos]
    packets = [[int(v) for v in spec.split(',')] for spec in args.packet]
    for packet in packets:
        assert all(v in movable for v in packet)
    # Propagate earliest and latest positions along SSA edges before creating variables.
    changed = True
    while changed:
        changed = False
        for packet in packets:
            starts = set(domains[packet[0]])
            for offset, v in enumerate(packet[1:], 1):
                starts.intersection_update(i - offset for i in domains[v])
            if not starts:
                print('INFEASIBLE empty packet', packet, flush=True)
                return
            for offset, v in enumerate(packet):
                d = sorted(start + offset for start in starts)
                changed |= len(d) < len(domains[v])
                domains[v] = d
        for source, uses in reads.items():
            for user in set(uses):
                a, b = domains[source], domains[user]
                if not a or not b:
                    print('INFEASIBLE empty domain', (source, user), flush=True)
                    return
                na = [i for i in a if i < b[-1]]
                nb = [i for i in b if i > a[0]]
                changed |= len(na) < len(a) or len(nb) < len(b)
                domains[source], domains[user] = na, nb

    m = cp_model.CpModel()
    true = m.new_constant(1)
    false = m.new_constant(0)
    slots = defaultdict(list)
    choices = {}
    for v in sorted(movable):
        p = {i: m.new_bool_var(f'at_{v}_{i}') for i in domains[v]}
        choices[v] = p
        m.add_exactly_one(p.values())
        for i, bit in p.items():
            slots[i].append(bit)
            if not (args.rotate or args.cross_only or args.force or args.drop or args.packet or args.before or args.balanced or args.stage):
                m.add_hint(bit, int(i == v))
    for i in sorted(movable):
        m.add_exactly_one(slots[i])

    for packet in packets:
        for start, literal in choices[packet[0]].items():
            for offset, v in enumerate(packet[1:], 1):
                m.add(literal == choices[v][start + offset])

    before_cache = {}
    def before(v, cut):
        key = (v, cut)
        if key in before_cache:
            return before_cache[key]
        d = domains[v]
        if d[-1] <= cut:
            return true
        if d[0] > cut:
            return false
        i = max(j for j in d if j <= cut)
        key = (v, i)
        if key not in before_cache:
            p = choices[v]
            b = m.new_bool_var(f'placed_{v}_{i}')
            m.add(b == sum(p[j] for j in d if j <= i))
            before_cache[key] = b
        return before_cache[key]

    for v, uses in reads.items():
        for u in set(uses):
            for i in domains[u]:
                if domains[v][-1] >= i:
                    m.add_implication(before(u, i), before(v, i - 1))

    # Prefix colors are physical singleton pools whenever they can meet a movable value.
    # Other addresses in the same tier are interchangeable.
    if args.color == 'global':
        pinned = set()
    elif args.color == 'boundary':
        pinned = {v for v in addr if v < left or v >= right or any(u >= right for u in reads[v])}
    elif args.color == 'tier':
        pinned = set()
    else:
        raise ValueError(args.color)
    cap = max(tier(a) for a in addr.values())
    singleton = set(addr[v] for v in pinned)
    resources = {(-a): [a] for a in sorted(singleton)}
    for t in range(1, cap + 1):
        remaining = [a for a in range((t - 1) ** 2 + 1, t ** 2 + 1) if a not in singleton]
        if remaining:
            resources[t] = remaining
    color_weight = {r: tier(a[0]) for r, a in resources.items()}
    live = defaultdict(list)
    costs = []
    colors = {}
    active_at = {}
    forced_tier = dict(args.force_tier)
    for v in addr:
        allowed = list(resources)
        if (args.pin_max is not None and tier(addr[v]) <= args.pin_max and v not in args.release
                or args.pin_min is not None and tier(addr[v]) >= args.pin_min and v not in args.release):
            allowed = [-addr[v] if addr[v] in singleton else tier(addr[v])]
        if v in pinned:
            allowed = [-addr[v]]
        elif args.color == 'tier' and (v < left or v >= right or any(u >= right for u in reads[v])):
            allowed = [tier(addr[v])]
        if v in forced_tier:
            allowed = [r for r in allowed if color_weight[r] == forced_tier[v]]
        colors[v] = {r: m.new_bool_var(f'color_{v}_{r}') for r in allowed}
        m.add_exactly_one(colors[v].values())
        for r, bit in colors[v].items():
            costs.append(len(reads[v]) * color_weight[r] * bit)
            control_color = -addr[v] if addr[v] in singleton else tier(addr[v])
            m.add_hint(bit, int(r == control_color))

        start = max(0, domains[v][0])
        end = max(domains[u][-1] for u in reads[v])
        memo = {}
        for cut in range(start, end):
            born = before(v, cut)
            pending = tuple(sorted(set(before(u, cut).index for u in reads[v]) - {true.index}))
            if not pending:
                continue
            if false.index in pending:
                active = born
            else:
                key = (born.index, pending)
                if key not in memo:
                    wait = [m.get_bool_var_from_proto_index(i) for i in pending]
                    active = m.new_bool_var(f'live_{v}_{cut}')
                    m.add_implication(active, born)
                    m.add_bool_or([~active] + [~p for p in wait])
                    for p in wait:
                        m.add_bool_or([~born, p, active])
                    memo[key] = active
                active = memo[key]
            active_at[v, cut] = active
            for r, bit in colors[v].items():
                key = (r, active.index)
                if active.index == true.index:
                    occupies = bit
                elif key in memo:
                    occupies = memo[key]
                else:
                    occupies = m.new_bool_var(f'occupies_{v}_{r}_{cut}')
                    m.add_implication(occupies, bit)
                    m.add_implication(occupies, active)
                    m.add_bool_or([~bit, ~active, occupies])
                    memo[key] = occupies
                live[r, cut].append(occupies)

    unique = set()
    for (r, cut), row in live.items():
        if len(row) <= len(resources[r]):
            continue
        key = (len(resources[r]), tuple(b.index for b in row))
        if key not in unique:
            m.add(sum(row) <= len(resources[r]))
            unique.add(key)
    if args.cliques:
        # Two lifetimes necessarily overlap if each birth precedes some use
        # of the other value (possibly even across a variable schedule cut).
        down = {v: set(reads.get(v, [])) for v in domains}
        changed = True
        while changed:
            changed = False
            for v in down:
                extended = down[v].union(*(down[u] for u in down[v]))
                if extended != down[v]:
                    down[v] = extended
                    changed = True

        def earlier(v, u):
            return domains[v][-1] < domains[u][0] or u in down[v]

        adjacent = {v: set() for v in addr}
        for v, w in combinations(addr, 2):
            if any(earlier(v, u) for u in reads[w]) and any(earlier(w, u) for u in reads[v]):
                adjacent[v].add(w)
                adjacent[w].add(v)
        cliques = set()
        for v, neighbors in adjacent.items():
            for priority in (lambda w: len(adjacent[w]),
                             lambda w: len(reads[w]),
                             lambda w: -domains[w][0],
                             lambda w: domains[w][-1]):
                ready = set(neighbors)
                clique = {v}
                while ready:
                    u = max(ready, key=lambda w: (priority(w), w))
                    ready &= adjacent[u]
                    clique.add(u)
                cliques.add(tuple(sorted(clique)))
        for clique in sorted(cliques):
            for r, pool in resources.items():
                row = [colors[v][r] for v in clique if r in colors[v]]
                if len(row) > len(pool):
                    key = (len(pool), tuple(b.index for b in row))
                    if key not in unique:
                        m.add(sum(row) <= len(pool))
                        unique.add(key)
        print('mandatory-overlap cliques', len(cliques), flush=True)

    # Initial inputs exist before instruction 0, even if a last use occurs there.
    for r, addresses in resources.items():
        m.add(sum(colors[v][r] for v in range(-32, 0) if r in colors[v]) <= len(addresses))

    for a, b in args.before:
        for i in domains[b]:
            m.add_implication(before(b, i), before(a, i - 1))

    for reference in args.prices:
        from pressure import prices
        scale = 64
        price = prices(reference, parse, cap, scale)
        credit = sum(p * (2 * t - 1) for (_, t), p in price.items())
        lower_terms = []
        for v, options in colors.items():
            alternatives = []
            for t in sorted({color_weight[r] for r in options}):
                contributions = []
                for (cut, pt), weight in price.items():
                    if pt != t:
                        continue
                    active = (true if v < 0 else false) if cut == -1 else active_at.get((v, cut), false)
                    contributions.append(weight * active)
                alternatives.append((len(reads[v]) * t * scale + sum(contributions),
                                     len(reads[v]) * t * scale + sum(
                                         weight for (_, pt), weight in price.items() if pt == t)))
            expressions, upper_bounds = zip(*alternatives)
            if len(alternatives) == 1:
                lower_terms.append(expressions[0])
            else:
                minimum = m.new_int_var(0, min(upper_bounds), f'priced_minimum_{v}')
                m.add_min_equality(minimum, expressions)
                lower_terms.append(minimum)
        m.add(sum(lower_terms) <= args.cap * scale + credit)

    objective = sum(costs)
    m.add(objective <= args.cap)
    if args.optimize:
        m.minimize(objective)
    s = cp_model.CpSolver()
    s.parameters.num_workers = args.workers
    s.parameters.max_time_in_seconds = args.seconds
    s.parameters.random_seed = 464
    s.parameters.log_search_progress = args.verbose
    print(f'window=[{left},{right}) movable={len(movable)} cap={args.cap} '
          f'color={args.color} slots={sum(map(len, choices.values()))} rows={len(unique)} '
          f'original_window_cost={sum(tier(addr[src]) for v in range(left,right) if v in addr for src in code[v][1])}',
          flush=True)
    status = s.solve(m)
    print(s.status_name(status), 'branches', s.num_branches, 'seconds', s.wall_time,
          'lower', s.best_objective_bound, flush=True)
    if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        return
    position = {v: (-1 if v < 0 else v) for v in (*addr, n)}
    for v, p in choices.items():
        position[v] = next(i for i, bit in p.items() if s.value(bit))
    color = {v: next(r for r, bit in opts.items() if s.value(bit)) for v, opts in colors.items()}
    candidate = emit(code, outputs, position, color, addr, resources, reads)
    score = score_4x4(candidate)
    assert score == s.value(objective), (score, s.value(objective))
    print('canonical', score, 'changed order', sum(v != position[v] for v in movable), flush=True)
    Path(args.output).write_text(candidate)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--input', default='work/control.ir')
    parser.add_argument('--output', default='work/probe.ir')
    parser.add_argument('--list', action='store_true')
    parser.add_argument('--left', type=int, default=69)
    parser.add_argument('--right', type=int, default=137)
    parser.add_argument('--band', type=int, default=6)
    parser.add_argument('--seconds', type=float, default=30)
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--cap', type=int, default=664)
    parser.add_argument('--optimize', action='store_true')
    parser.add_argument('--prices', action='append', default=[])
    parser.add_argument('--cliques', action='store_true')
    parser.add_argument('--verbose', action='store_true')
    parser.add_argument('--color', choices=['global', 'boundary', 'tier'], default='tier')
    parser.add_argument('--balanced', type=int, nargs=4, action='append', default=[])
    parser.add_argument('--rotate', type=int, nargs=3, action='append', default=[])
    parser.add_argument('--stage', type=int, nargs='+')
    parser.add_argument('--reroute', type=int, nargs=3, action='append', default=[])
    parser.add_argument('--drop', type=int, nargs='*', default=[])
    parser.add_argument('--force-tier', type=int, nargs=2, action='append', default=[])
    parser.add_argument('--pin-max', type=int)
    parser.add_argument('--pin-min', type=int)
    parser.add_argument('--release', type=int, nargs='*', default=[])
    parser.add_argument('--packet', action='append', default=[])
    parser.add_argument('--before', type=int, nargs=2, action='append', default=[])
    parser.add_argument('--force', type=int, nargs=2, action='append', default=[])
    parser.add_argument('--move', type=int, nargs='*')
    parser.add_argument('--split', type=int)
    parser.add_argument('--cross', type=int, nargs='*', default=[])
    parser.add_argument('--cross-only', type=int, nargs=2)
    solve(parser.parse_args())

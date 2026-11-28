"""Joint CP-SAT scheduling and coloring with fixed-address physical seams."""
import argparse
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
    choices = {}
    for end in args.flex:
        spine = [end]
        while len(spine) < 3:
            predecessors = [v for v in code[spine[-1]][1] if v in inside and code[v][0] == 'add']
            if len(predecessors) != 1:
                break
            spine.append(predecessors[0])
        assert len(spine) == 3 and set(spine) <= inside
        tail = [next(s for s in code[v][1] if s != prev) for v, prev in zip(spine, spine[1:])]
        leaves = list(code[spine[-1]][1]) + tail
        assert len(set(leaves)) == 4
        for index, v in enumerate(spine[::-1]):
            choices[v] = [(0, leaves), (1, leaves)] if index == 0 else [(1, leaves)]
    m = cp_model.CpModel()
    pos = {}
    pmin, pmax = {}, {}
    for v in [*addr, n]:
        if v in inside:
            lo, hi = max(left, v-args.band), min(right-1, v+args.band)
            pos[v] = m.new_int_var(lo, hi, f'p{v}')
            m.add_hint(pos[v], v)
        else:
            lo = hi = max(left-1, min(v, right))
            pos[v] = lo
        pmin[v], pmax[v] = lo, hi
    m.add_all_different([pos[v] for v in sorted(inside)])
    for clause in args.before:
        a, b = map(int, clause.split(','))
        m.add(pos[a] < pos[b])

    fixed_reads = defaultdict(list)
    dynamic_reads = defaultdict(list)
    operand = {}
    groups = defaultdict(list)
    for v, (_, src) in enumerate(code):
        if v in choices:
            chain_src = [s for s in src if s in choices]
            for s in chain_src:
                fixed_reads[s].append(v)
            for index, leaves in choices[v]:
                bits = {}
                for s in leaves:
                    bit = m.new_bool_var(f'use{s}_at{v}_{index}')
                    bits[s] = bit
                    groups[tuple(leaves)].append((s, bit))
                    dynamic_reads[s].append((v, bit))
                m.add_exactly_one(bits.values())
                operand[v, index] = bits
        else:
            for s in src:
                fixed_reads[s].append(v)
    for leaves, terms in groups.items():
        for s in leaves:
            m.add_exactly_one(bit for v, bit in terms if v == s)
    for (v, index), bits in operand.items():
        if index == 0:
            m.add(sum(i * bits[s] for i, s in enumerate(bits)) <
                  sum(i * operand[v, 1][s] for i, s in enumerate(bits)))
    for v in outs:
        fixed_reads[v].append(n)
    pinned = {v for v in addr if v not in inside or any(u >= right for u in fixed_reads[v])}
    active = {v for v in addr if v < right and (v in inside or dynamic_reads[v] or any(u >= left for u in fixed_reads[v]))}
    # Within a tier, addresses with identical pinned reservations are interchangeable.
    # All addresses touched by a pinned interval are kept as singleton colors.
    singles = {addr[v] for v in pinned & active}
    resources = {-a: [a] for a in sorted(singles)}
    for t in range(1, 8):
        free = sorted(set(range((t-1)**2+1, t*t+1)) - singles)
        if free:
            resources[t] = free
    intervals = defaultdict(list)
    baseline = sum(len(fixed_reads[v]) * tier(addr[v]) for v in addr)
    costs = []
    colors = {}
    ends = {}
    for v in sorted(active):
        readers = fixed_reads[v]
        variable_readers = dynamic_reads[v]
        destinations = [pos[u] for u in readers if u >= left]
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
            end = m.new_int_var(left, right, f'e{v}')
            m.add_max_equality(end, destinations)
        ends[v] = end
        start = pos[v]
        size = m.new_int_var(1, right-left+1, f'l{v}')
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
                if t > args.max_tier or abs(t-old) > args.radius:
                    continue
                bit = m.new_bool_var(f'v{v}_in{key}')
                bits[key] = bit
                intervals[key].append(m.new_optional_interval_var(start, size, end, bit, f'I{v}_{key}'))
                costs.append(weight*t*bit)
                m.add_hint(bit, int(addr[v] in pool))
            m.add_exactly_one(bits.values())
            colors[v] = bits
    for key, ivs in intervals.items():
        capacity = len(resources[key])
        if capacity == 1:
            m.add_no_overlap(ivs)
        else:
            m.add_cumulative(ivs, [1]*len(ivs), capacity)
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
                dead_at = dict.fromkeys(pool, left-1)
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
                    src = tuple(s for s in src if s in choices) + tuple(
                        next(s for s, bit in operand[v, index].items() if self.value(bit))
                        for index, _ in choices[v])
                lines.append(op+' '+','.join(str(assigned[s]) for s in (v,*src)))
            lines.append(','.join(str(assigned[v]) for v in outs))
            ir = '\n'.join(lines)+'\n'
            score = score_4x4(ir)
            assert score == round(self.objective_value), (score, self.objective_value)
            print('witness', score, 'moved', sum(v != p for p,v in enumerate(ordering,left)),
                  'bound', self.best_objective_bound, flush=True)
            Path(args.output).write_text(ir)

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
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--before', action='append', default=[])
    ap.add_argument('--flex', type=int, action='append', default=[])
    ap.add_argument('--verbose', action='store_true')
    solve(ap.parse_args())

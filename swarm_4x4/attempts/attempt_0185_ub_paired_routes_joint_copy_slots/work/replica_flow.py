"""Joint CP-SAT flow of tier-resident replicas on a fixed arithmetic timeline."""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
import heapq
from itertools import combinations, product
import json
from math import isqrt
from pathlib import Path
import time

import numpy as np
from ortools.sat.python import cp_model


HISTORY = Path('../../attempts/attempt_0094_ub_paired_routes_joint_copy_slots/work/dual')
CAPACITY = {1 << i: 2*i + 1 for i in range(7)}
INF = 1 << 45


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def tier(bit):
    return bit.bit_length()


def address_bit(address):
    return 1 << isqrt(address - 1)


@dataclass(frozen=True)
class Operation:
    name: str
    dst: int
    src: tuple


class Trace:
    def __init__(self, path):
        lines = Path(path).read_text().splitlines()
        self.inputs = tuple(map(int, lines[0].split(',')))
        self.address = dict(enumerate(self.inputs))
        self.root = dict(enumerate(range(32)))
        self.gaps = [[]]
        self.arithmetic = []
        memory = {address: v for v, address in self.address.items()}
        for line in lines[1:-1]:
            name, args = line.split()
            address, *sources = map(int, args.split(','))
            src = tuple(memory[s] for s in sources)
            dst = len(self.root)
            op = Operation(name, dst, src)
            self.address[dst] = address
            memory[address] = dst
            if name == 'copy':
                self.root[dst] = self.root[src[0]]
                self.gaps[-1].append(op)
            else:
                self.root[dst] = dst
                self.arithmetic.append(op)
                self.gaps.append([])
        self.outputs = tuple(memory[int(a)] for a in lines[-1].split(','))
        self.roots = tuple(v for v, r in self.root.items() if v == r)

    def useful_forks(self, arity=2):
        born = dict.fromkeys(range(32), 0)
        consumers = defaultdict(list)
        for gap, op in enumerate(self.arithmetic + [Operation('exit', -1, self.outputs)]):
            for copy in self.gaps[gap]:
                born[copy.dst] = gap
            if op.dst >= 0:
                born[op.dst] = gap + 1
            for src in op.src:
                consumers[src].append(gap)
        by_root = defaultdict(list)
        for replica, reads in consumers.items():
            by_root[self.root[replica]].append((born[replica], max(reads)))
        return sorted(
            root for root, lifetimes in by_root.items()
            if any(max(b for b, _ in group) <= min(e for _, e in group)
                   for group in combinations(lifetimes, arity))
        )

    def signature(self):
        norm = {r: i for i, r in enumerate(self.roots)}
        def semantic(sources):
            return tuple(norm[self.root[v]] for v in sources)
        return (
            tuple((op.name, semantic(op.src)) for op in self.arithmetic),
            semantic(self.outputs),
        )


@dataclass(frozen=True)
class Event:
    kind: str
    op: Operation | None = None
    cut: int | None = None


def timeline(trace, released, gap_slots):
    events = [Event('input', cut=0)]
    for gap, copies in enumerate(trace.gaps):
        slots = gap_slots[gap]
        omitted = 0
        for op in copies:
            if trace.root[op.dst] in released:
                omitted += 1
            else:
                events.extend([Event('slot')] * max(slots, omitted))
                events.append(Event('fixed', op=op))
                omitted = 0
        events.extend([Event('slot')] * max(slots, omitted))
        op = (trace.arithmetic[gap] if gap < len(trace.arithmetic)
              else Operation('exit', -1, trace.outputs))
        events.append(Event('pre', op=op, cut=2*gap + 1))
        events.append(Event('arith', op=op, cut=2*gap + 2 if op.dst >= 0 else None))
    return events


@cache
def transitions(width, allow_copy):
    """Arrays of (source mask, target mask, written tier bit, read price)."""
    result = []
    for before in range(1, 128):
        if before.bit_count() > width:
            continue
        after = before
        while after:
            result.append((before, after, 0, 0))
            after = (after - 1) & before
        if allow_copy:
            for new_bit in CAPACITY:
                if before & new_bit:
                    continue
                kept = before
                while True:
                    if kept.bit_count() < width:
                        result.append((before, kept | new_bit, new_bit, tier(before & -before)))
                    if not kept:
                        break
                    kept = (kept - 1) & before
    return np.asarray(result, dtype=np.int64).T


@cache
def trimmed_transitions(width, allow_copy, allow_arithmetic_read):
    before, after, new, charge = edges = transitions(width, allow_copy)
    dropped = before & ~after
    # Exact lifetime ends can only occur when this root is read. Arithmetic
    # reads and copy sources use the cheapest tier in the incoming mask.
    eligible = (new != 0) | allow_arithmetic_read
    keep = (dropped == 0) | (eligible & (dropped == (before & -before)))
    return tuple(values[keep] for values in edges)


class RootGraph:
    def __init__(self, root, width, moving, trace, events, price, budget, scale, allowed, trim):
        self.root = root
        start = 0 if root < 32 else next(
            t for t, e in enumerate(events) if e.kind == 'arith' and e.op.dst == root)
        read_counts = {
            t: count for t, e in enumerate(events)
            if e.kind == 'pre' and (count := sum(trace.root[s] == root for s in e.op.src))
        }
        finish = max(read_counts)
        read_price = np.array([0] + [tier(m & -m) for m in range(1, 128)], dtype=np.int64)
        fwd = np.full((finish - start + 1, 128), INF, dtype=np.int64)
        tables = []
        for t in range(start, finish + 1):
            event = events[t]
            reading = read_counts.get(t, 0)
            if t == start:
                before = np.zeros(7, dtype=np.int64)
                after = np.array(tuple(CAPACITY), dtype=np.int64)
                new = charge = before
            else:
                copy_slot = event.kind == 'slot' and moving
                if trim:
                    arithmetic_read = event.kind == 'arith' and t-1 in read_counts
                    before, after, new, charge = trimmed_transitions(width, copy_slot, arithmetic_read)
                else:
                    before, after, new, charge = transitions(width, copy_slot)
            edge_cost = scale * (charge + reading * read_price[after])
            if event.cut is not None:
                edge_cost += price[event.cut, after]
                mask_allowed = allowed[event.cut][after]
                if trim and t == finish:
                    mask_allowed &= np.isin(after, list(CAPACITY))
                before, after, new, edge_cost = (
                    arr[mask_allowed] for arr in (before, after, new, edge_cost))
            j = t - start
            prev = fwd[j-1, before] if j else 0
            np.minimum.at(fwd[j], after, prev + edge_cost)
            tables.append((before, after, new, edge_cost))
        self.minimum = int(fwd[-1].min())
        self.layers = {}
        if self.minimum != budget:
            return
        backward = np.zeros(128, dtype=np.int64)
        for j in reversed(range(len(tables))):
            before, after, new, edge_cost = tables[j]
            prev = fwd[j-1, before] if j else 0
            keep = prev + edge_cost + backward[after] == budget
            self.layers[start+j] = list(zip(
                before[keep].tolist(), after[keep].tolist(), new[keep].tolist(),
            ))
            prev_cost = np.full(128, INF, dtype=np.int64)
            np.minimum.at(prev_cost, before[keep], edge_cost[keep] + backward[after[keep]])
            backward = prev_cost


def fixed_schedule(trace, events, variable_roots):
    births = {r: 0 for r in range(32) if r not in variable_roots}
    ends = {}
    cost = 0
    for t, event in enumerate(events):
        if event.kind not in {'fixed', 'arith'}:
            continue
        op = event.op
        if op.dst >= 0 and trace.root[op.dst] not in variable_roots:
            births[op.dst] = t
        for s in op.src:
            if trace.root[s] not in variable_roots:
                ends[s] = t
                cost += tier(address_bit(trace.address[s]))
    usage = defaultdict(Counter)
    for v, birth in births.items():
        bit = address_bit(trace.address[v])
        for t in range(birth, ends[v]):
            usage[t][bit] += 1
    return usage, cost


def emit(trace, events, choices, variable_roots, path, arity):
    root_memory = {}
    plan = {}
    addresses = {}
    lifetimes = {}
    for r in range(32):
        root_memory[r] = {choices[r, 0][1]: r} if r in variable_roots else {}
        addresses[r] = (choices[r, 0][1] if r in variable_roots
                        else address_bit(trace.address[r]))
        lifetimes[r] = [0, 1]
    for t, e in enumerate(events[1:], start=1):
        if e.kind == 'slot':
            for r in variable_roots:
                edge = choices.get((r, t))
                if edge is None or not edge[2]:
                    continue
                before, _, new = edge
                dst = len(trace.root) + t
                src = root_memory[r][before & -before]
                plan[t] = Operation('copy', dst, (src,))
                addresses[dst] = new
                lifetimes[dst] = [t, t+1]
                root_memory[r][new] = dst
        if e.kind in {'arith', 'fixed'}:
            op = e.op
            src = []
            for s in op.src:
                r = trace.root[s]
                if r in variable_roots:
                    assert e.kind == 'arith'
                    mask = choices[r, t-1][1]
                    s = root_memory[r][mask & -mask]
                src.append(s)
            plan[t] = Operation(op.name, op.dst, tuple(src))
            if op.dst >= 0:
                addresses[op.dst] = (choices[op.dst, t][1] if op.dst in variable_roots
                                     else address_bit(trace.address[op.dst]))
                lifetimes[op.dst] = [t, t+1]
                if op.dst in variable_roots:
                    root_memory[op.dst] = {addresses[op.dst]: op.dst}
        if t in plan:
            for s in plan[t].src:
                lifetimes[s][1] = max(lifetimes[s][1], t)
    physical = {}
    for bit, cap in CAPACITY.items():
        band = tier(bit)
        free = list(range((band-1)**2 + 1, band**2 + 1))
        live = []
        values = sorted((lifetimes[v][0], v) for v, b in addresses.items() if b == bit)
        for start, v in values:
            while live and live[0][0] <= start:
                _, cell = heapq.heappop(live)
                heapq.heappush(free, cell)
            assert free, (bit, cap, v, start)
            physical[v] = cell = heapq.heappop(free)
            heapq.heappush(live, (lifetimes[v][1], cell))
    def cells(values):
        return ','.join(str(physical[v]) for v in values)
    lines = [cells(range(32))]
    reads = Counter()
    for op in plan.values():
        reads[op.name] += sum(tier(addresses[s]) for s in op.src)
        if op.name == 'exit':
            lines.append(cells(op.src))
        else:
            lines.append(op.name + ' ' + cells((op.dst, *op.src)))
    Path(path).write_text('\n'.join(lines) + '\n')
    emitted = Trace(path)
    assert emitted.signature() == trace.signature()
    return reads, emitted.useful_forks(arity), sum(op.name == 'copy' for op in plan.values())



def matched_fork(model, trace, events, root, route, arity):
    """A witness binds a birth and later arithmetic consumers to live replicas."""
    consumption = defaultdict(list)
    presence = {}
    for t, choices in route.items():
        source = events[t].op
        reads = events[t].kind == 'pre' and any(trace.root[v] == root for v in source.src)
        for bit in CAPACITY:
            options = [take for take, (_, after, _) in choices if after & bit]
            presence[t, bit] = options
            if reads:
                selected = [take for take, (_, after, _) in choices if after & -after == bit]
                if selected:
                    consumption[bit].append((t, selected))
    witnesses = []
    for t, choices in route.items():
        for take, (before, after, new) in choices:
            if not new:
                continue
            for kept in combinations(bits(before & after), arity-1):
                tiers = (*kept, new)
                later_reads = [[(end, read) for end, read in consumption[bit] if end > t]
                               for bit in tiers]
                for selected in product(*later_reads):
                    spanning = [
                        presence[v, bit]
                        for (end, _), bit in zip(selected, tiers)
                        for v in range(t+1, end)
                    ]
                    if not all(spanning):
                        continue
                    witness = model.new_bool_var(f'fork_{root}_{len(witnesses)}')
                    witnesses.append(witness)
                    model.add(witness <= take)
                    model.add(sum(x for _, read in selected for x in read) == arity
                              ).only_enforce_if(witness)
                    uncertain = [terms for terms in spanning
                                 if not any(isinstance(x, int) for x in terms)]
                    if uncertain:
                        model.add(sum(x for terms in uncertain for x in terms)
                                  == len(uncertain)).only_enforce_if(witness)
    fork = model.new_bool_var(f'useful_{root}')
    model.add(sum(witnesses) == fork)
    return fork


def solve(args):
    tick = time.monotonic()
    trace = Trace(args.control)
    copy_roots = {trace.root[op.dst] for ops in trace.gaps for op in ops}
    released = set(trace.roots) if args.all_roots else set(args.roots)
    variable = released | (set(trace.roots) - copy_roots if args.recolor else set())
    assert variable <= set(trace.roots)
    raw = json.loads(Path(args.dual).read_text())
    if args.safe_slots:
        assert args.all_roots, 'price-derived whole-gap bounds require all routes to be released'
        gap_slots = raw['gap_caps']
    else:
        gap_slots = [args.slots] * len(trace.gaps)
    events = timeline(trace, released, gap_slots)
    raw_allowed = raw['allowed']
    scale = raw['cost_scale']
    prices = np.zeros((2*len(trace.arithmetic)+2, 7), dtype=np.int64)
    for cut, band, charge in raw['prices']:
        prices[cut, band-1] = charge
    occupancy = np.array([[int(bool(m & bit)) for bit in CAPACITY] for m in range(128)])
    price = prices @ occupancy.T
    budgets = {int(r): b for r, b in raw['budgets'].items()}
    assert sum(budgets.values()) - prices @ np.arange(1, 14, 2) @ np.ones(len(prices), dtype=np.int64) == 665*scale
    usage, fixed_cost = fixed_schedule(trace, events, variable)
    fixed_priced = fixed_cost * scale + sum(
        prices[e.cut, tier(bit)-1] * count
        for t, e in enumerate(events) if e.cut is not None for bit, count in usage[t].items())
    assert fixed_priced == sum(budgets[r] for r in set(trace.roots)-variable)
    model = cp_model.CpModel()
    incoming_tier = defaultdict(list)
    copies_at = defaultdict(list)
    copy_choices = {}
    assert set(args.require_overlap) <= released
    useful = {}
    flows = {}
    for r in sorted(variable):
        allowed = defaultdict(lambda: np.zeros(128, dtype=bool))
        for e in events:
            if e.cut is not None:
                allowed[e.cut][raw_allowed.get(f'{r},{e.cut}', [])] = True
        width = args.width if r in released else 1
        graph = RootGraph(r, width, r in released, trace, events, price, budgets[r], scale, allowed, args.trim)
        if not graph.layers:
            print('No budget-tight path', r, graph.minimum, budgets[r], flush=True)
            return
        prev = None
        root_copies = []
        route = {}
        for t, layer in sorted(graph.layers.items()):
            current = defaultdict(list)
            outgoing = defaultdict(list)
            choices = []
            for i, edge in enumerate(layer):
                before, after, new = edge
                take = model.new_bool_var(f'e_{r}_{t}_{i}') if len(layer) > 1 else 1
                choices.append((take, edge))
                outgoing[before].append(take)
                current[after].append(take)
                for bit in bits(after):
                    incoming_tier[t, bit].append(take)
                if new:
                    copies_at[t].append(take)
                    root_copies.append(take)
            flows[r, t] = choices
            route[t] = choices
            if prev is None:
                model.add_exactly_one([take for take, _ in choices])
            else:
                for mask in prev.keys() | outgoing.keys():
                    model.add(sum(prev[mask]) == sum(outgoing[mask]))
            prev = current
        copy_choices[r] = root_copies
        if r in released and (args.objective == 'useful' or args.min_forks or r in args.require_overlap):
            useful[r] = matched_fork(model, trace, events, r, route, args.fork_arity)
            if r in args.require_overlap:
                model.add(useful[r] == 1)
    for t, e in enumerate(events):
        for bit, capacity in CAPACITY.items():
            residents = sum(incoming_tier[t, bit]) + usage[t][bit]
            if e.cut is not None and prices[e.cut, tier(bit)-1] > 0:
                model.add(residents == capacity)
            else:
                model.add(residents <= capacity)
    for t, e in enumerate(events):
        if e.kind != 'slot':
            continue
        active = sum(copies_at[t])
        model.add(active <= 1)
        if args.pack and events[t-1].kind == 'slot':
            model.add(active <= sum(copies_at[t-1]))
    fixed_count = sum(e.kind == 'fixed' for e in events)
    total = fixed_count + sum(x for xs in copy_choices.values() for x in xs)
    if args.max_copies is not None:
        model.add(total <= args.max_copies)
    if args.min_forks:
        model.add(sum(useful.values()) >= args.min_forks)
    if args.objective == 'useful':
        model.maximize(len(events) * sum(useful.values()) - total)
    else:
        model.minimize(total)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = args.workers
    solver.parameters.random_seed = 185
    print('Model', len(events), 'events', len(variable), 'variable roots',
          len(released), 'released copy routes', sum(map(len, flows.values())),
          'arcs', len(model.proto.variables), 'variables', f'{time.monotonic()-tick:.2f}s',
          flush=True)
    status = solver.solve(model)
    print(solver.status_name(status), 'objective', solver.objective_value,
          'bound', solver.best_objective_bound, 'solver seconds', solver.wall_time, flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return
    selected = {key: next(edge for take, edge in options if solver.value(take))
                for key, options in flows.items()}
    reads, forks, copies = emit(trace, events, selected, variable, args.output, args.fork_arity)
    assert sum(reads.values()) == 665
    assert set(args.require_overlap) <= set(forks)
    assert len(forks) >= args.min_forks
    assert {r for r, active in useful.items() if solver.value(active)} <= set(forks)
    print('Emitted', args.output, 'score', sum(reads.values()), 'copies', copies,
          'useful forks', forks, 'read costs', dict(reads), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--control', default='work/control.ir')
    p.add_argument('--dual', default='work/dual.json')
    p.add_argument('--output', default='work/flow.ir')
    p.add_argument('--all-roots', action='store_true', help='permit copies of intermediate values as well')
    p.add_argument('--fork-arity', type=int, choices=[2, 3], default=2)
    p.add_argument('--roots', type=int, nargs='*', default=[7, 11, 15, 30])
    p.add_argument('--require-overlap', type=int, nargs='*', default=[])
    p.add_argument('--trim', action='store_true', help='end replicas exactly at their last read')
    p.add_argument('--pack', action='store_true', help='left-justify copies within empty slot runs')
    p.add_argument('--min-forks', type=int, default=0)
    p.add_argument('--max-copies', type=int)
    p.add_argument('--safe-slots', action='store_true', help='size each gap from the integer price replay')
    p.add_argument('--slots', type=int, default=2)
    p.add_argument('--width', type=int, default=2)
    p.add_argument('--seconds', type=float, default=15)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--recolor', action='store_true')
    p.add_argument('--objective', choices=['copies', 'useful'], default='copies')
    p.add_argument('--inventory', action='store_true')
    a = p.parse_args()
    if a.inventory:
        trace = Trace(a.control)
        for gap, ops in enumerate(trace.gaps):
            for op in ops:
                print(gap, trace.root[op.dst], trace.address[op.src[0]], trace.address[op.dst])
    else:
        solve(a)


if __name__ == '__main__':
    main()

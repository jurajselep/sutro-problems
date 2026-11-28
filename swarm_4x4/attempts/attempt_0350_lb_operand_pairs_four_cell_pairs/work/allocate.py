"""Exhaustive tier allocation and optional residency on the frozen SSA order."""
import argparse
from collections import defaultdict
from dataclasses import dataclass, field
import json
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
IR = HERE.parent / 'candidate' / 'best_4x4.ir'

@dataclass
class Value:
    birth: int
    original_address: int
    direction: int | None
    reads: list[int] = field(default_factory=list)

    @property
    def end(self):
        return max([self.birth, *self.reads]) + 1

def parse():
    lines = IR.read_text().splitlines()
    inputs = list(map(int, lines[0].split(',')))
    data = [Value(0, addr, i) for i, addr in enumerate(inputs)]
    mem = dict(zip(inputs, range(len(inputs)), strict=True))
    demand = defaultdict(list)
    ops = []
    for i, line in enumerate(lines[1:-1]):
        op, args = line.split()
        dst, *sources = map(int, args.split(','))
        src = [mem[addr] for addr in sources]
        for v in src:
            data[v].reads.append(i)
        if op == 'mul':
            for v in src:
                assert data[v].direction is not None
                demand[data[v].direction].append(i)
        elif op != 'copy':
            assert all(data[v].direction is None for v in src)
        direction = data[src[0]].direction if op == 'copy' else None
        mem[dst] = len(data)
        ops.append((op, len(data), src))
        data.append(Value(i+1, dst, direction))
    outputs = [mem[addr] for addr in map(int, lines[-1].split(','))]
    for v in outputs:
        data[v].reads.append(len(ops))
    assert sum(len(v.reads) * (1+isqrt(v.original_address-1)) for v in data) == 665
    return data, ops, outputs, demand

def model_for(data, demand, zero_tiers):
    model = cp_model.CpModel()
    # N values use at most N address names. Any address above N+9 can
    # use an unused address in [10,N+9], preserving both cheap thresholds.
    max_tier = 1 + isqrt(len(data) + 8)
    live = defaultdict(list)
    directions = defaultdict(list)
    for i, v in enumerate(data):
        if v.direction is not None:
            directions[v.direction].append(i)
    assignment = []
    objective = []
    for i, v in enumerate(data):
        slots = []
        for t in range(1, max_tier+1):
            end_options = {v.end}
            if zero_tiers and t <= max(zero_tiers) and v.direction is not None:
                last = max(demand[v.direction], default=-1)
                if v.end <= last:
                    end_options.add(last+1)
                    end_options.update(data[j].birth for j in directions[v.direction]
                                       if v.end < data[j].birth <= last)
            for end in sorted(end_options):
                x = model.new_bool_var(f'v{i}t{t}end{end}')
                slots.append((t, end, x))
                objective.append(len(v.reads)*t*x)
                for stage in range(v.birth, end):
                    live[t, stage].append(x)
        model.add_exactly_one([x for _, _, x in slots])
        assignment.append(slots)
    for (tier, _), occupants in live.items():
        model.add(sum(occupants) <= 2*tier-1)
    for threshold in zero_tiers:
        for direction, copies in directions.items():
            last = max(demand[direction], default=-1)
            copies = [i for i in copies if data[i].birth <= last]
            choices = [(i, end, x) for i in copies for t, end, x in assignment[i]
                       if t <= threshold]
            # The condition can change only at an interval endpoint.
            stages = sorted({data[i].birth for i, _, _ in choices} |
                            {end for _, end, _ in choices if end <= last})
            for stage in stages:
                present = [x for i, end, x in choices if data[i].birth <= stage < end]
                missed = {i for i, end, _ in choices if data[i].birth <= stage and end <= stage}
                for i in missed:
                    earlier = [x for j, end, x in choices if j == i and end <= stage]
                    model.add(sum(present) >= sum(earlier))
    model.minimize(sum(objective))
    return model, assignment

def realize(data, ops, outputs, tiers, ends):
    addresses = []
    occupied = defaultdict(dict)
    for i, v in enumerate(data):
        tier = tiers[i]
        avail = range((tier-1)**2+1, tier*tier+1)
        addr = next(a for a in avail if occupied[tier].get(a, 0) <= v.birth)
        occupied[tier][addr] = ends[i]
        addresses.append(addr)
    lines = [','.join(map(str, addresses[:32]))]
    lines.extend(op + ' ' + ','.join(map(str, (addresses[i], *(addresses[j] for j in src))))
                 for op, i, src in ops)
    lines.append(','.join(str(addresses[i]) for i in outputs))
    return '\n'.join(lines) + '\n'

def solve(zero_tiers, seconds, cutoff):
    data, ops, outputs, demand = parse()
    model, assignment = model_for(data, demand, zero_tiers)
    if cutoff is not None:
        model.add(sum(t * len(v.reads) * x for v, slots in zip(data, assignment, strict=True)
                      for t, _, x in slots) <= cutoff)
    if not zero_tiers:
        for v, slots in zip(data, assignment, strict=True):
            for t, _, x in slots:
                model.add_hint(x, int(t == 1 + isqrt(v.original_address-1)))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 350
    solver.parameters.linearization_level = 2
    status = solver.solve(model)
    result = dict(zero_tiers=zero_tiers, status=solver.status_name(status),
                  bound=solver.best_objective_bound, branches=solver.num_branches)
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        tiers, lifespans = zip(*(next((t, end) for t, end, x in slots if solver.value(x))
                                 for slots in assignment), strict=True)
        path = HERE / ('allocation-' + '-'.join(map(str, zero_tiers)) + '.ir')
        path.write_text(realize(data, ops, outputs, tiers, lifespans))
        result.update(cost=solver.objective_value, file=path.name)
    print(json.dumps(result), flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('zero_tiers', nargs='*', type=int, choices=(2, 3))
    parser.add_argument('--seconds', type=float, default=10)
    parser.add_argument('--cutoff', type=int)
    args = parser.parse_args()
    solve(args.zero_tiers, args.seconds, args.cutoff)

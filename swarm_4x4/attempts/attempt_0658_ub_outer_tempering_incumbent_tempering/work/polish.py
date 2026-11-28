from collections import Counter
from math import isqrt
from pathlib import Path
from time import perf_counter
import json
import sys

from ortools.sat.python import cp_model

from audit import work, _parse, score_4x4

TIERS = 8

def solve(path):
    started = perf_counter()
    text = path.read_text()
    inputs, ops, outputs = _parse(text)
    memory = {addr: value for value, addr in enumerate(inputs)}
    addresses = list(inputs)
    births = [0] * len(inputs)
    last_reads = [0] * len(inputs)
    reads = Counter()
    dag = []

    for i, (op, args) in enumerate(ops):
        dest, *src = args
        if op != 'copy' and len(src) == 1:
            src.insert(0, dest)
        dependencies = [memory[addr] for addr in src]
        reads.update(dependencies)
        for value in dependencies:
            last_reads[value] = i
        memory[dest] = len(addresses)
        addresses.append(dest)
        births.append(i + 1)
        # Even an unread write must avoid clobbering other live values.
        last_reads.append(i + 1)
        dag.append((op, dependencies))
    exits = [memory[addr] for addr in outputs]
    reads.update(exits)
    for value in exits:
        last_reads[value] = len(ops)

    model = cp_model.CpModel()
    flags = [[model.new_bool_var('') for _ in range(TIERS)] for _ in births]
    for value, flags_by_tier in enumerate(flags):
        model.add_exactly_one(flags_by_tier)
        for tier, flag in enumerate(flags_by_tier):
            model.add_hint(flag, int(tier == isqrt(addresses[value] - 1)))
    live_sets = {frozenset(v for v, birth in enumerate(births) if birth <= cut <= last_reads[v])
                 for cut in range(len(ops) + 1)}
    for live in live_sets:
        if any(live < other for other in live_sets):
            continue
        for tier in range(TIERS):
            model.add(sum(flags[v][tier] for v in sorted(live)) <= 2 * tier + 1)
    model.minimize(sum(reads[v] * (tier + 1) * flag for v, row in enumerate(flags) for tier, flag in enumerate(row)))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 2.5
    status = solver.solve(model)
    result = {'file': path.name, 'status': solver.status_name(status),
              'restricted_lower_bound': solver.best_objective_bound, 'direct': score_4x4(text)}

    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        busy_until = [-1] * (TIERS**2 + 1)
        allocation = []
        for value, birth in enumerate(births):
            tier = next(t for t, flag in enumerate(flags[value]) if solver.value(flag))
            addr = next(a for a in range(tier**2 + 1, (tier + 1)**2 + 1) if busy_until[a] < birth)
            busy_until[addr] = last_reads[value]
            allocation.append(addr)

        def addresses_at(variables):
            return ','.join(str(allocation[value]) for value in variables)

        instructions = [f'{op} {addresses_at([i + len(inputs), *src])}' for i, (op, src) in enumerate(dag)]
        ir = '\n'.join([addresses_at(range(len(inputs))), *instructions, addresses_at(exits)]) + '\n'
        result['score'] = score_4x4(ir)
        assert result['score'] == round(solver.objective_value) <= result['direct']
        path.with_name(path.stem + '-exact.ir').write_text(ir)

    result['seconds'] = perf_counter() - started
    return result

if __name__ == '__main__':
    for path in map(Path, sys.argv[1:]):
        print(json.dumps(solve(path)), flush=True)

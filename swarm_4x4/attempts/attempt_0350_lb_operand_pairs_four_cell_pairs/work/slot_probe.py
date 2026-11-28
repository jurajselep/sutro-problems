"""Loss-aware coordinate-slot relaxation for fixed ADD/COPY histories."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
from random import Random

from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
ANCHORS = next(HERE.parents[2].glob("attempts/attempt_0227_*/work"))
TIERS = (4, 9)

def options(ops, masks=()):
    mem = {a: 1 << (a - 1) for a in range(1, 33)}
    live = {t: set() for t in TIERS}
    pending = {t: {} for t in TIERS}
    out = {}
    for stage in range(len(ops) + 1):
        fastest = {}
        for address, value in sorted(mem.items(), reverse=True):
            if value:
                fastest[value] = address
        for tier in TIERS:
            current = {v for v, a in fastest.items() if a <= tier}
            pending[tier].update((v, stage) for v in live[tier] - current)
            live[tier] = current
        for address, value in sorted(mem.items()):
            if value:
                debits = tuple((t, pending[t][value]) for t in TIERS if value in pending[t])
                out.setdefault((value, tuple(address > t for t in TIERS), debits), (stage, address))
        if stage < len(ops):
            op, dst, *src = ops[stage]
            match op:
                case 'copy':
                    mem[dst] = mem[src[0]]
                case 'add':
                    mem[dst] = mem[src[0]] ^ mem[src[1]]
                case 'cancel':
                    mem[dst] = masks[src[0]] if masks else 1 << (32 + src[0])
    return out

def solve(data, masks=(), pair_cuts=False, budget='min', seconds=0.3, soft=False):
    row = data['row']
    opts = options(data['ops'], masks)
    model = cp_model.CpModel()
    forms, pay = defaultdict(list), defaultdict(list)
    variables = []
    for (value, slow, debits), placement in opts.items():
        count = model.new_int_var(0, 3, f'ports{len(variables)}')
        variables.append((count, value, slow, debits, placement))
        forms[value].append(count)
        for tier, loss in debits:
            pay[tier, value, loss].append(count)
    active = []
    for value, ports in forms.items():
        used = model.new_bool_var(f'active{value}')
        model.add(sum(ports) >= used)
        model.add(sum(ports) <= 3 * used)
        active.append(used)
    model.add(sum(active) == data['distinct'])
    model.add(sum(v[0] for v in variables) == 2 * row[7])
    model.add(sum(v[0] for v in variables if v[2][0]) == row[4])
    model.add(sum(v[0] for v in variables if v[2][1]) <= row[10] - 31)
    cuts = [1 << i for i in range(32)]
    if pair_cuts:
        cuts += [(1 << i) | (1 << j) for i in range(32) for j in range(i)]
    shortages = []
    for cut in cuts:
        coverage = sum(p for value, ports in forms.items()
                       if (value & cut).bit_count() % 2 for p in ports)
        if soft:
            short = model.new_int_var(0, 4, f'short{cut}')
            model.add(coverage + short >= 4)
            shortages.append(short)
        else:
            model.add(coverage >= 4)
    charges = []
    for key, ports in pay.items():
        charge = model.new_bool_var(f'charge{key}')
        model.add(sum(ports) >= 1).only_enforce_if(charge)
        model.add(sum(ports) == 0).only_enforce_if(~charge)
        charges.append(charge)
    if budget == 'zero':
        model.add(sum(charges) == 0)
    if soft:
        model.minimize(sum(shortages))
    elif budget == 'min':
        model.minimize(sum(charges))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 350
    status = solver.solve(model)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = [(v, place, solver.value(x), debits)
                  for x, v, _, debits, place in variables if solver.value(x)]
        score = len({(tier, v, loss) for v, _, _, ds in chosen for tier, loss in ds})
        objective = int(solver.objective_value) if soft else score
        return solver.status_name(status), objective, solver.best_objective_bound, chosen
    return solver.status_name(status), None, None, None

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pairs', action='store_true')
    parser.add_argument('--soft', action='store_true')
    args = parser.parse_args()
    for path in sorted(ANCHORS.glob('anchor-*.json')):
        data = json.loads(path.read_text())
        for budget in (('any', 'zero') if args.soft else ('min',)):
            result = solve(data, pair_cuts=args.pairs, seconds=5, budget=budget, soft=args.soft)
            print(path.stem, budget, *result[:3], flush=True)

if __name__ == '__main__':
    main()

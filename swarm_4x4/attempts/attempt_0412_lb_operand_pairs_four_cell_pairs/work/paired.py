"""Simultaneous product candidates and their exterior coefficients."""
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
ATTEMPTS = ROOT / 'attempts'
OLDER = next(ATTEMPTS.glob('attempt_0350_*/work'))
ANCHORS = next(ATTEMPTS.glob('attempt_0227_*/work'))
WIDTH = 32
PERM = [(i, j) for j in range(WIDTH) for i in range(j)]
COORD = {pair: 1 << k for k, pair in enumerate(PERM)}
OUTPUTS = [
    sum(COORD[4*i+k, 16+4*k+j] for k in range(4))
    for i in range(4) for j in range(4)
]

def edges(ops, masks, mode="all"):
    memory = {a: 1 << (a-1) for a in range(1, 33)}
    cheap = {4: set(), 9: set()}
    debit = {4: {}, 9: {}}
    answer = {}
    for stage, inst in enumerate([*ops, None]):
        for tier in cheap:
            now = {v for a, v in memory.items() if a <= tier and v}
            debit[tier].update((v, stage) for v in cheap[tier]-now)
            cheap[tier] = now
        for (a, u), (b, v) in itertools.combinations(memory.items(), 2):
            if not u or not v or u == v:
                continue
            losses = tuple(sorted((tier, x, debit[tier][x]) for tier in cheap
                                  for x in (u, v) if x in debit[tier]))
            if mode == "zero" and losses:
                continue
            if mode == "no-slow" and any(x in debit[4] and x not in cheap[4] for x in (u,v)):
                continue
            tiers = tuple(int(a > t)+int(b > t) for t in cheap)
            key = tuple(sorted((u, v))), tiers, losses
            answer.setdefault(key, (stage, a, b))
        if inst is None:
            return answer
        op, dst, *src = inst
        if op == 'copy':
            memory[dst] = memory[src[0]]
        elif op == 'add':
            memory[dst] = memory[src[0]] ^ memory[src[1]]
        elif op == 'cancel':
            memory[dst] = masks[src[0]]
        else:
            raise ValueError(inst)

def exterior(u, v):
    return sum(
        (((v >> j & 1)*u ^ (u >> j & 1)*v) & ((1 << j)-1)) << (j*(j-1)//2)
        for j in range(1, WIDTH)
    )

def reduce(x, basis):
    while x and x.bit_length() in basis:
        x ^= basis[x.bit_length()]
    return x

def scan(data):
    candidates = edges(data['ops'], data.get('masks', []))
    for zero in (False, True):
        pairs = {p for p, _, losses in candidates if not zero or not losses}
        basis = {}
        for p in sorted(pairs):
            x = reduce(exterior(*p), basis)
            if x:
                basis[x.bit_length()] = x
        print('zero' if zero else 'all', len(pairs), len(basis),
              sum(not reduce(o, basis) for o in OUTPUTS))

if __name__ == '__main__':
    import sys
    for name in sys.argv[1:]:
        print(name)
        scan(json.loads(Path(name).read_text()))


def solve(data, zero, seconds, fullness=False):
    from collections import defaultdict
    from ortools.sat.python import cp_model
    cand = edges(data['ops'], data.get('masks', []), "zero" if zero else "all")
    model = cp_model.CpModel()
    ports, pay, bypair = defaultdict(list), defaultdict(list), defaultdict(list)
    picked = []
    row = data['row']
    for (pair, tiers, losses), place in cand.items():
        if zero and losses:
            continue
        var = model.new_int_var(0, 3, f'p{len(picked)}')
        picked.append((var, pair, tiers, losses, place))
        for x in pair:
            ports[x].append(var)
        for loss in losses:
            pay[loss].append(var)
        bypair[pair].append(var)
    model.add(sum(v for v, *_ in picked) == row[7])
    model.add(sum(ts[0]*v for v, _, ts, *_ in picked if ts[0]) == row[4])
    model.add(sum(ts[1]*v for v, _, ts, *_ in picked if ts[1]) <= row[10]-31)
    active = []
    for xs in ports.values():
        used = model.new_bool_var(f'a{len(active)}')
        model.add(sum(xs) >= used)
        model.add(sum(xs) <= 3 * used)
        active.append(used)
    model.add(sum(active) == data['distinct'])
    charges = []
    for xs in pay.values():
        debit = model.new_bool_var(f'd{len(charges)}')
        model.add(sum(xs) == 0).only_enforce_if(~debit)
        model.add(sum(xs) >= 1).only_enforce_if(debit)
        charges.append(debit)
    if not zero:
        model.minimize(sum(charges))
    pairs = list(bypair)
    paircounts = []
    for p in pairs:
        count = model.new_int_var(0, 3, f'c{len(paircounts)}')
        model.add(sum(bypair[p]) == count)
        paircounts.append(count)
    for mask in [1 << i for i in range(32)] + [(1 << i)|(1 << j) for i,j in PERM]:
        model.add(sum(c for c, (u,v) in zip(paircounts,pairs)
                      if ((u|v)&mask) and ((u&mask).bit_count()%2 or (v&mask).bit_count()%2)) >= 4)
    vecs = [exterior(*p) for p in pairs]
    for k in range(len(PERM)):
        if any(o >> k & 1 for o in OUTPUTS):
            model.add(sum(c for c, x in zip(paircounts,vecs) if x >> k & 1) >= 1)
    enabled = []
    for c in paircounts:
        b = model.new_bool_var(f'e{len(enabled)}')
        model.add(c >= b)
        model.add(c <= 3*b)
        enabled.append(b)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 412
    import time
    end = time.monotonic() + seconds
    rounds = 0
    while (remaining := end-time.monotonic()) > 0:
        solver.parameters.max_time_in_seconds = remaining
        status = solver.solve(model)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print('solve', zero, solver.status_name(status), rounds,
                  solver.best_objective_bound, flush=True)
            return
        chosen = [(solver.value(v), p,t,d,a) for v,p,t,d,a in picked if solver.value(v)]
        basis = {}
        for n, p, *_ in chosen:
            y = reduce(exterior(*p), basis)
            if y:
                basis[y.bit_length()] = y
        misses = [o for o in OUTPUTS if reduce(o,basis)]
        if not fullness or not misses:
            result = dict(status=solver.status_name(status), debit=solver.objective_value,
                          bound=solver.best_objective_bound, rank=len(basis),
                          outputs=16-len(misses), chosen=chosen)
            print('solve', zero, rounds, {k:v for k,v in result.items() if k!='chosen'},
                  flush=True)
            return result
        for o in misses:
            pivot = reduce(o, basis).bit_length() - 1
            # Complete echelon reduction is needed to evaluate a linear functional.
            def parity(x):
                for lead, val in sorted(basis.items(), reverse=True):
                    if x >> (lead-1) & 1:
                        x ^= val
                return x >> pivot & 1
            model.add_bool_or([b for b,x in zip(enabled,vecs) if parity(x)])
        rounds += 1
        if rounds % 10 == 0:
            print('progress',zero,rounds,solver.objective_value,len(misses),flush=True)
    print('deadline',zero,rounds,flush=True)

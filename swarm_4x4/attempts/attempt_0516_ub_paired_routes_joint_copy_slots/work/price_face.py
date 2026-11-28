"""CP-SAT over price-minimal replica masks on the fixed arithmetic cuts.

A copy gap needs one birth per new target tier. With only those births,
the cheapest existing replica can seed the cheapest new tier first. Any
cheaper route needs an extra birth, and tier one is the cheapest temporary
replica it could create. We keep the least copy count at minimum read cost.

At the price floor every root must use a minimum-priced path, and all priced
capacities are saturated. We couple the cuts and relax capacity within gaps.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path

import numpy as np
from ortools.sat.python import cp_model

from ir_tools import parse

MASKS = list(range(1, 128))
BITS = np.array([[(mask >> i) & 1 for i in range(7)] for mask in MASKS], dtype=np.int64)
CHEAPEST = np.array([(mask & -mask).bit_length() for mask in MASKS], dtype=np.int64)
INF = 10**12


def transition(a, b):
    added = b & ~a
    n = added.bit_count()
    if not n:
        return 0, 0
    src = (a & -a).bit_length()
    cheap = min(src, (added & -added).bit_length())
    return min((src + (n-1)*cheap, n), (src+n, n+1))


def price_inputs(path, prices_path):
    events, roots, _, _ = parse(path)
    starts, reads = dict.fromkeys(range(32), 0), defaultdict(Counter)
    cut = 0
    for op, dst, operands in events.values():
        if op == 'copy':
            continue
        cut += 1
        for i in operands:
            reads[roots[i]][cut] += 1
        cut += 1
        if dst is not None:
            starts[roots[dst]] = cut
    data = json.loads(Path(prices_path).read_text())
    prices = np.zeros((cut, 7), dtype=np.int64)
    for when, tier, price in data['prices']:
        prices[when, tier-1] = price
    identities = {r: i for i, r in reversed(list(enumerate(roots)))}
    return starts, reads, data, prices, identities


def solve(args):
    starts, reads, data, prices, identities = price_inputs(args.input, args.prices)
    scale = data['cost_scale']
    pairs = [[transition(a, b) for b in MASKS] for a in MASKS]
    gap, copies = np.moveaxis(np.array(pairs, dtype=np.int64), -1, 0)
    gap *= scale
    arith = np.array([[INF if b & ~a else 0 for b in MASKS] for a in MASKS], dtype=np.int64)
    rent = prices @ BITS.T
    m = cp_model.CpModel()
    capacity = defaultdict(list)
    edges_with_copies = []
    mask_vars = {}
    overlap_roots = {}
    differences = []
    baseline_reads, baseline_copies = {}, Counter()
    if args.different:
        events, roots, tiers, _ = parse(args.input)
        cut = 0
        for op, dst, operands in events.values():
            if op == 'copy':
                baseline_copies[roots[dst], cut+1] += 1
            else:
                cut += 1
                for src in operands:
                    baseline_reads[roots[src], cut] = tiers[src]
                cut += 1
    possible_copy_gaps = defaultdict(list)
    for r, start in starts.items():
        last = max(reads[r])
        payments = rent[start:last+1] + np.array(
            [reads[r][cut] for cut in range(start, last+1)]
        )[:, None]*scale*CHEAPEST
        front = [np.where(BITS.sum(axis=1) == 1, payments[0], INF)]
        steps = [gap if cut % 2 else arith for cut in range(start+1, last+1)]
        for i, matrix in enumerate(steps, 1):
            front.append((front[-1][:, None]+matrix).min(axis=0)+payments[i])
        backward = [None]*len(front)
        backward[-1] = np.zeros(len(MASKS), dtype=np.int64)
        for i in reversed(range(len(steps))):
            backward[i] = (steps[i]+payments[i+1]+backward[i+1]).min(axis=1)
        minimum = int(front[-1].min())
        assert minimum == data['budgets'][str(identities[r])]

        mask = {}
        domains = []
        for i, (prefix, suffix) in enumerate(zip(front, backward)):
            cut = start+i
            domain = np.flatnonzero(prefix+suffix == minimum)
            domains.append(domain)
            vals = [MASKS[k] for k in domain]
            mask[i] = m.new_int_var_from_domain(cp_model.Domain.from_values(vals), f'mask_{r}_{cut}')
            mask_vars[r, cut] = mask[i]
            if args.different and (r, cut) in baseline_reads:
                tier = baseline_reads[r, cut]
                changes = [int(CHEAPEST[j] != tier) for j in domain]
                if any(changes):
                    diff = m.new_bool_var(f'read_change_{r}_{cut}')
                    m.add_allowed_assignments([mask[i], diff], list(zip(vals, changes)))
                    differences.append(diff)
            for tier in range(7):
                bits = BITS[domain, tier]
                if min(bits) == max(bits):
                    capacity[cut, tier].append(int(bits[0]))
                else:
                    used = m.new_bool_var(f'live_{r}_{cut}_{tier}')
                    m.add_allowed_assignments([mask[i], used], list(zip(vals, bits.tolist())))
                    capacity[cut, tier].append(used)

        if args.maximize_overlap and r < 32:
            witnesses = []
            for early, late in combinations(sorted(k for k, n in reads[r].items() if n), 2):
                a_domain = domains[early-start]
                b_domain = domains[late-start]
                pairs = [(MASKS[a], MASKS[b])
                         for a in a_domain for b in b_domain
                         if CHEAPEST[a] != CHEAPEST[b] and
                         MASKS[a] & (1 << (int(CHEAPEST[b])-1))]
                if pairs:
                    witness = m.new_bool_var(f'overlap_{r}_{early}_{late}')
                    m.add_allowed_assignments([mask[early-start], mask[late-start]], pairs).only_enforce_if(witness)
                    witnesses.append(witness)
            if witnesses:
                gain = m.new_bool_var(f'overlap_{r}')
                m.add(sum(witnesses) == gain)
                overlap_roots[r] = gain

        for i, matrix in enumerate(steps, 1):
            cut = start+i
            score = front[i-1][:, None] + matrix + payments[i] + backward[i]
            aa, bb = np.where(score == minimum)
            if cut % 2:
                cc = copies[aa, bb].tolist()
                if max(cc):
                    possible_copy_gaps[r].append((cut-1)//2)
                n = m.new_int_var(min(cc), max(cc), f'copies_{r}_{cut}')
                edges_with_copies.append(n)
                if args.different:
                    fixed_count = baseline_copies[r, cut]
                    if any(c != fixed_count for c in cc):
                        diff = m.new_bool_var(f'copy_change_{r}_{cut}')
                        m.add(n != fixed_count).only_enforce_if(diff)
                        m.add(n == fixed_count).only_enforce_if(~diff)
                        differences.append(diff)
                m.add_allowed_assignments([mask[i-1], mask[i], n],
                                          [(MASKS[a], MASKS[b], c) for a, b, c in zip(aa, bb, cc)])
            else:
                m.add_allowed_assignments([mask[i-1], mask[i]], [(MASKS[a], MASKS[b]) for a, b in zip(aa, bb)])

    if args.gaps:
        Path(args.gaps).write_text(json.dumps(possible_copy_gaps, sort_keys=True))
    for (cut, tier), lits in capacity.items():
        cap = 2*tier+1
        available = max(0, min(cap, args.max_address-tier**2))
        m.add(sum(lits) <= available)
        if prices[cut, tier]:
            m.add(sum(lits) == cap)
    if args.different:
        m.add_bool_or(differences)
    count = sum(edges_with_copies)
    if args.copy_cap is not None:
        m.add(count <= args.copy_cap)
    if args.maximize_overlap:
        m.maximize(sum(overlap_roots.values()))
    else:
        m.minimize(count)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = args.workers
    solver.parameters.random_seed = 516
    print(m.model_stats(), flush=True)
    status = solver.solve(m)
    label = 'overlap upper bound' if args.maximize_overlap else 'copy lower bound'
    print(solver.status_name(status), label, solver.best_objective_bound,
          'wall time', round(solver.wall_time, 3), flush=True)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        print('relaxed copy count', solver.value(count), flush=True)
        if args.maximize_overlap:
            print('relaxed overlap roots', [r for r, v in overlap_roots.items() if solver.value(v)], flush=True)
        if args.out:
            Path(args.out).write_text(json.dumps({f'{r}:{k}': solver.value(x)
                                                 for (r, k), x in mask_vars.items()}))


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--input', default='work/control.ir')
    p.add_argument('--prices', default='work/prices.json')
    p.add_argument('--seconds', type=int, default=60)
    p.add_argument('--workers', type=int, default=2)
    p.add_argument('--copy-cap', type=int)
    p.add_argument('--max-address', type=int, default=49)
    p.add_argument('--out')
    p.add_argument('--gaps')
    p.add_argument('--maximize-overlap', action='store_true')
    p.add_argument('--different', action='store_true')
    solve(p.parse_args())

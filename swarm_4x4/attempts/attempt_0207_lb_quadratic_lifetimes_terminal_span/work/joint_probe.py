"""Exact two-tier support frontiers, with deadline and residual constraints."""
from itertools import combinations
from pathlib import Path
import argparse
import json

from ortools.sat.python import cp_model
from window_probe import build, window


def representation(sources, target):
    """Find one solution and a kernel basis for the binary source equation."""
    pivots, kernel = {}, []
    for j, x in enumerate(sources):
        mask = 1 << j
        while x and (p := x.bit_length()) in pivots:
            v, u = pivots[p]
            x, mask = x ^ v, mask ^ u
        if x:
            pivots[x.bit_length()] = (x, mask)
        else:
            kernel.append(mask)
    rhs = 0
    while target:
        v, u = pivots[target.bit_length()]
        target, rhs = target ^ v, rhs ^ u
    return rhs, kernel


def require_span(model, used, sources, target, label):
    if not target:
        return
    rhs, kernel = representation([s[2] for s in sources], target)
    parameters = [model.new_bool_var(f'{label}.kernel.{i}') for i in range(len(kernel))]
    for i, (identity, _, _) in enumerate(sources):
        bit = 1 << i
        terms = [p for p, vector in zip(parameters, kernel) if vector & bit]
        first = bool(rhs & bit)
        if not terms:
            if first:
                model.add(used[identity] == 1)
            continue
        chosen = model.new_bool_var(f'{label}.coef.{i}')
        model.add_bool_xor(terms + [chosen if first else chosen.Not()])
        model.add_implication(chosen, used[identity])


def frontier(boundary, fresh, groups, quad, stop, s, variant, actual):
    carry = [(-a, a, q) for a, q in boundary]
    created = [(t, a, q) for t, (a, q) in fresh.items()]
    sources = carry + created
    model = cp_model.CpModel()
    used = {j: model.new_bool_var(f'use.{j}') for j, _, _ in sources}
    for r, targets in sorted(groups.items()):
        for deadline, residual in targets:
            available = [source for source in created if source[0] < (
                deadline if variant != 'pooled' else stop + 1)]
            if variant == 'split':
                require_span(model, used, carry, residual, f'{r}.{deadline}.carry')
                require_span(model, used, available, residual ^ quad[deadline], f'{r}.{deadline}.fresh')
            else:
                require_span(model, used, carry + available, quad[deadline], f'{r}.{deadline}')
    cheap = sum(used[j] for j, a, _ in sources if a <= s)
    expensive = sum(used[j] for j, a, _ in sources if a > s)
    lo = sum(n for a, n in actual.items() if a <= s)
    hi = sum(n for a, n in actual.items() if a > s)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = 2
    solver.parameters.random_seed = 207
    model.minimize(cheap * (len(sources) + 1) + expensive)
    assert solver.solve(model) == cp_model.OPTIMAL
    result = [(solver.value(cheap), solver.value(expensive))]
    while result[-1][1]:
        model.add(expensive < result[-1][1])
        status = solver.solve(model)
        if status == cp_model.INFEASIBLE:
            break
        assert status == cp_model.OPTIMAL
        result.append((solver.value(cheap), solver.value(expensive)))
    assert any(c <= lo and e <= hi for c, e in result)
    return result


def probe(path, all_windows=False):
    cost, states, args, kinds, dsts, quad, ends = build(path)
    cuts = [0, *sorted(ends)]
    windows = combinations(range(17), 2) if all_windows else ((0, 16), (0, 1), (1, 16), (7, 16), (11, 16), (15, 16))
    for i, j in windows:
        stop = cuts[j]
        boundary, fresh, groups, actual = window(states, args, kinds, dsts, quad, ends, cuts[i], stop)
        for s in (4, 16, 25):
            result = {variant: frontier(boundary, fresh, groups, quad, stop, s, variant, actual)
                      for variant in ('pooled', 'deadline', 'split')}
            for left, right in zip(result.values(), list(result.values())[1:]):
                assert all(any(a <= c and b <= e for a, b in left) for c, e in right)
            # These physical reads cannot serve as the first read of any
            # selected boundary or fresh product version.
            merge = [(a, t) for g in groups.values() for t, _ in g for v, a in args[t]
                     if v > cuts[i] and quad[v] and kinds[v] != 'mul']
            internal = (sum(a <= s for a, _ in merge), sum(a > s for a, _ in merge))
            merge_frontier = [(a + internal[0], b + internal[1]) for a, b in result['split']]
            actual_tiers = (sum(n for a, n in actual.items() if a <= s),
                            sum(n for a, n in actual.items() if a > s))
            assert any(a <= actual_tiers[0] and b <= actual_tiers[1] for a,b in merge_frontier)
            yield dict(path=path.name, cost=cost, starts_after=i, ends_after=j, threshold=s,
                       ranks=dict(sorted((r, len(g)) for r, g in groups.items())),
                       actual=actual_tiers, terminal_internal=internal, merge=merge_frontier,
                       **result)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='+', type=Path)
    parser.add_argument('--all-windows', action='store_true')
    args = parser.parse_args()
    for path in args.paths:
        for row in probe(path, args.all_windows):
            print(json.dumps(row), flush=True)

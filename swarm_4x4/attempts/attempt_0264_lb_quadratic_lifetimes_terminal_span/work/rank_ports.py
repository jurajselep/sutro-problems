"""Rank and residency relaxation for the two-tier quadratic read frontier."""
import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from ortools.sat.python import cp_model
from rank_components import build, component_floor, form_rank, frontier, window


OUTPUT_MASKS = tuple(sum(1 << (32 * (4*i+k) + 16 + 4*k+j) for k in range(4))
                     for i in range(4) for j in range(4))


def signature(form, blocks):
    return (form_rank(form), *(2 * (form & mask).bit_count() for mask in blocks))


def rank_options(versions, ranks, rank, unary, tier, root_deadlines, step):
    # Coalesce choices only when both counts and deadline credits coincide.
    available = [v for v in versions.items() if ranks[v[1]][0]]
    for size in range(1, 2 if unary else 3):
        for choice in combinations(available, size):
            values = [ranks[v] for _, v in choice]
            if size == 1:
                if rank != values[0]:
                    continue
            elif any(not abs(a - b) <= c <= a + b
                     for a, b, c in zip(*values, rank)):
                continue
            credits = tuple(sorted(v for _, v in choice if step <= root_deadlines.get(v, 0)))
            cheap = sum(a <= tier for a, _ in choice)
            yield cheap, size - cheap, credits


def optimize(counts, *model_data):
    cost, states, args, kinds, quad, start, stop, tier, prefix, root_deadlines, blocks = model_data
    ranks = {v: signature(q, blocks) for v, q in quad.items()}
    model = cp_model.CpModel()
    cheap, costly, merges = [], [], []
    read_root = defaultdict(list)
    for step in range(start + 1, stop + 1):
        rank = ranks[step]
        if not rank[0] or kinds[step] == 'mul':
            assert step not in prefix
            continue
        options = sorted(set(rank_options(states[step-1], ranks, rank,
                                          kinds[step] == 'copy', tier, root_deadlines, step)))
        actual = [(a, v) for v,a in args[step] if ranks[v][0]]
        actual_cheap = sum(a <= tier for a,_ in actual)
        actual_roots = tuple(sorted(v for _,v in actual if step <= root_deadlines.get(v, 0)))
        assert (actual_cheap, len(actual) - actual_cheap, actual_roots) in options
        choose = [model.new_bool_var(f'gate_{step}_option_{i}') for i in range(len(options))]
        model.add_exactly_one(choose)
        for key, (c, e, credit) in zip(choose, options):
            cheap.append(c * key)
            costly.append(e * key)
            if c + e == 2:
                merges.append(key)
            for root in credit:
                read_root[root].append(key)
        if step in prefix:
            model.add(sum(merges) >= prefix[step])
    for root in root_deadlines:
        model.add_bool_or(read_root[root])
    cheap, costly = sum(cheap), sum(costly)
    # The counts include all physical quadratic reads, even cancellation
    # events omitted by this relaxation. Test joint feasibility under both.
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = 3
    solver.parameters.random_seed = 264
    capped = model.clone()
    capped.add(cheap <= counts[0])
    capped.add(costly <= counts[1])
    assert solver.solve(capped) in (cp_model.OPTIMAL, cp_model.FEASIBLE), model_data[0]
    floors = {}
    for a, b in ((1,0), (0,1), (1,1), (1,2)):
        objective = a * cheap + b * costly
        model.minimize(objective)
        status = solver.solve(model)
        assert status == cp_model.OPTIMAL, (model_data[0], start, stop, tier, solver.status_name(status))
        floors[a,b] = solver.value(objective)
    return floors


def probe(path, use_blocks):
    cost, states, args, kinds, dsts, quad, ends = build(path)
    cuts = [0, *sorted(ends)]
    stats = []
    for j, start in enumerate(cuts[:-1]):
        stop = cuts[-1]
        boundary, fresh, groups, actual = window(states, args, kinds, dsts, quad, ends, start, stop)
        targets = sorted((t, quad[t]) for group in groups.values() for t, _ in group)
        ids = [states[start][a] for a, _ in boundary] + list(fresh)
        roots = [(0, q) for _, q in boundary] + [(t, q) for t, (_, q) in fresh.items()]
        n, deadlines = component_floor(roots, targets)
        prefix = {t: component_floor(roots, targets[:i+1])[0]
                  for i, (t, _) in enumerate(targets)}
        for tier in (4, 16, 25):
            actual_pair = (sum(n for a, n in actual.items() if a <= tier),
                           sum(n for a, n in actual.items() if a > tier))
            data = cost, states, args, kinds, quad, start, stop, tier, prefix, {
                ids[i]: stop for i, stop in deadlines.items()}, OUTPUT_MASKS if use_blocks else ()
            f = optimize(actual_pair, *data)
            baseline = frontier(boundary, fresh, groups, quad, stop, tier, 'split', actual)
            terminal = [(a, t) for t, _ in targets for v, a in args[t]
                        if quad[v] and v > start and kinds[v] != 'mul']
            old = {}
            for a,b in f:
                old[a,b] = min(a * (c + sum(p <= tier for p,_ in terminal)) +
                               b * (e + sum(p > tier for p,_ in terminal)) for c,e in baseline)
            stats.append({k: max(0, f[k] - old[k]) for k in f})
            if (j in (0, 7, 11, 15) and tier == 4) or j == 0:
                print(path.name, cost, 'cut', j, 'tier', tier, 'ranks',
                      {r: len(g) for r,g in sorted(groups.items())}, 'merges', n,
                      'objectives', list(f), 'old', list(old.values()),
                      'new', list(f.values()), 'actual', actual_pair, flush=True)
    print(path.name, 'strict cuts/tiers by objective',
          {k: sum(s[k] > 0 for s in stats) for k in stats[0]}, 'max gains',
          {k: max(s[k] for s in stats) for k in stats[0]}, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='+', type=Path)
    parser.add_argument('--global-rank-only', action='store_true')
    args = parser.parse_args()
    for path in args.paths:
        probe(path, not args.global_rank_only)

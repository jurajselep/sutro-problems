"""Group residual output forms by alternating GF(2) rank at permanent-write cuts."""
import csv
import sys
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
REPO = SWARM.parent
CACHE = next((SWARM / 'attempts').glob('attempt_0098_*/work/dependency_paths.py'))
sys.path.insert(0, str(CACHE.parent))
from dependency_paths import bits, build, rank_mod


@cache
def form_rank(form):
    return rank_mod([], form_rows(form))


def reduction(generators):
    pivots = {}
    for vector in generators:
        while vector:
            p = vector.bit_length()
            if p not in pivots:
                pivots[p] = vector
                break
            vector ^= pivots[p]
    ordered = sorted(pivots.items(), reverse=True)

    def project(vector):
        for p, pivot in ordered:
            if vector & (1 << (p - 1)):
                vector ^= pivot
        return vector
    return project


def support_floor(available, targets, search_cap=3000):
    """Certify the minimum number of selected sources, when the search fits."""
    available = list(dict.fromkeys(v for v in available if v))
    dimension = rank_mod([], targets)
    if not dimension:
        return 0, 0, True
    assert rank_mod(available, targets) == 0
    mandatory, optional = [], []
    for i, vector in enumerate(available):
        dest = mandatory if rank_mod(available[:i] + available[i + 1:], targets) else optional
        dest.append(vector)
    project = reduction(mandatory)
    want = [project(v) for v in targets]
    optional = list(dict.fromkeys(project(v) for v in optional if project(v)))
    need = rank_mod([], want)
    for size in range(need, len(optional) + 1):
        attempts = comb(len(optional), size)
        if attempts > search_cap:
            return len(mandatory) + size, dimension, False
        search_cap -= attempts
        if any(rank_mod(subset, want) == 0 for subset in combinations(optional, size)):
            return len(mandatory) + size, dimension, True
    raise AssertionError("available sources do not span the target")


@cache
def form_rows(form):
    rows = [0] * 32
    for term in bits(form):
        i, j = divmod(term, 32)
        rows[i] ^= 1 << j
        rows[j] ^= 1 << i
    return tuple(rows)


def rank_capacity(sources, targets):
    """Charge their joint row-space dimension to per-source row ranks."""
    need = rank_mod([], (row for form in targets for row in form_rows(form)))
    if not need:
        return 0
    remaining = need
    for count, capacity in enumerate(sorted(map(form_rank, sources), reverse=True), 1):
        remaining -= capacity
        if remaining <= 0:
            return count
    raise AssertionError("insufficient row-space capacity")


def trace_rows(path):
    score, states, args, kinds, dsts, quad, ends = build(path)
    rows = []
    for cut in [0, *sorted(ends)[:-1]]:
        unfinished = [v for v in ends if v > cut]
        # Replay with all cut quadratic forms zeroed, preserving actual suffix products.
        new = dict.fromkeys(states[cut].values(), 0)
        for gate in range(cut + 1, len(states)):
            if kinds[gate] == 'mul':
                new[gate] = quad[gate]
            else:
                new[gate] = 0
                for value, _ in args[gate]:
                    new[gate] ^= new[value]
        residual = [quad[value] ^ new[value] for value in unfinished]
        groups = defaultdict(list)
        for vector in residual:
            groups[form_rank(vector)].append(vector)
        boundary = [(a, quad[v]) for a, v in sorted(states[cut].items()) if quad[v]]
        products = [(dsts[v], quad[v]) for v in kinds
                    if v > cut and kinds[v] == 'mul' and quad[v]]
        actual = [(a, v) for gate in kinds if gate > cut for v, a in args[gate] if quad[v]]
        actually_read = set(actual)
        assert rank_mod([quad[v] for a, v in actually_read
                         if v <= cut or kinds[v] == 'mul'],
                        [quad[v] for v in unfinished]) == 0
        carry_ports = {(a, v) for a, v in actual if v <= cut}
        # Canonical residual is span of the *actually read* boundary forms.
        assert rank_mod([quad[v] for a, v in carry_ports], residual) == 0
        # A fresh nonzero product cannot itself be an exact output (ranks 2 vs 8).
        assert all(form_rank(quad[v]) == 8 and kinds[v] != 'mul' for v in unfinished)
        carry_total, _, carry_total_exact = support_floor([v for _, v in boundary], residual)
        all_total, _, all_total_exact = support_floor(
            [v for _, v in boundary + products], [quad[v] for v in unfinished])
        for threshold in (1, 4, 9, 16, 25):
            for expensive in (False, True):
                belongs = lambda addr: (addr > threshold) == expensive
                other = [x for a, x in boundary if not belongs(a)]
                paid = [x for a, x in boundary if belongs(a)]
                project = reduction(other)
                projected = [project(v) for v in residual]
                paid_projected = [project(v) for v in paid]
                floor, dim, exact = support_floor(paid_projected, projected)
                capacity = rank_capacity(paid_projected, projected)
                flex_project = reduction(other + [v for _, v in products])
                flex_floor, flex_dim, flex_exact = support_floor(
                    [flex_project(v) for v in paid], [flex_project(quad[v]) for v in unfinished])
                group_floors = [f'{r}:{support_floor(paid_projected, [project(v) for v in xs])[0]}'
                                for r, xs in sorted(groups.items())]
                actual_carry = sum(belongs(a) for a, _ in carry_ports)
                assert max(floor, capacity, flex_floor) <= actual_carry
                # Schedule-independent replay of product contributions: freely
                # recombine all products and boundary forms, charging each paid source.
                free_full = [x for a, x in boundary + products if not belongs(a)]
                paid_full = [x for a, x in boundary + products if belongs(a)]
                full_project = reduction(free_full)
                full_paid_projected = [full_project(v) for v in paid_full]
                full_target_projected = [full_project(quad[v]) for v in unfinished]
                all_floor, all_dim, all_exact = support_floor(full_paid_projected, full_target_projected)
                all_capacity = rank_capacity(full_paid_projected, full_target_projected)
                actual_full = sum(belongs(a) for a, _ in actual)
                assert max(all_floor, all_capacity) <= actual_full
                rows.append(dict(file=path.name, score=score, finalized=16-len(unfinished),
                    cut=cut, threshold=threshold, tier='high' if expensive else 'low',
                    group_counts=' '.join(f'{r}:{len(xs)}' for r, xs in sorted(groups.items())),
                    group_dims=' '.join(f'{r}:{rank_mod([], map(project, xs))}' for r, xs in sorted(groups.items())),
                    carry_dim=dim, carry_floor=floor, carry_exact=exact, capacity=capacity,
                    group_floors=' '.join(group_floors), actual_carry=actual_carry,
                    flex_dim=flex_dim, flex_floor=flex_floor, flex_exact=flex_exact,
                    all_dim=all_dim, all_floor=all_floor, all_exact=all_exact,
                    all_capacity=all_capacity, actual_full=actual_full,
                    carry_total=carry_total, carry_total_exact=carry_total_exact,
                    all_total=all_total, all_total_exact=all_total_exact))
    return rows


def main():
    default = [WORK.parent / 'candidate/best_4x4.ir', REPO / 'matmul/submissions/best_667.ir']
    default += sorted((SWARM / 'attempts').glob('attempt_0077_*/work/*colored.ir'))
    default += sorted((SWARM / 'attempts').glob('attempt_0084_*/work/sym_1_strassen.ir'))
    rows = []
    for path in list(map(Path, sys.argv[1:])) or default:
        batch = trace_rows(path)
        rows.extend(batch)
        h4 = [r for r in batch if r['threshold'] == 4 and r['tier'] == 'high']
        pairs = list(zip(batch[::2], batch[1::2]))
        for low, high in pairs:
            if low['all_total_exact']:
                assert low['all_floor'] + high['all_floor'] <= low['all_total']
            if low['carry_total_exact']:
                assert low['carry_floor'] + high['carry_floor'] <= low['carry_total']
        print(path.name, batch[0]['score'],
              'carry gains', sum(r['carry_floor'] > r['carry_dim'] for r in batch),
              'full gains', sum(r['all_floor'] > r['all_dim'] for r in batch),
              'row-rank gains over dimension', sum(r['capacity'] > r['carry_dim'] for r in batch),
              sum(r['all_capacity'] > r['all_dim'] for r in batch),
              'joint gaps', sum(lo['carry_total'] > lo['carry_floor'] + hi['carry_floor'] for lo, hi in pairs),
              sum(lo['all_total'] > lo['all_floor'] + hi['all_floor'] for lo, hi in pairs),
              'inexact', sum(not (r['carry_exact'] and r['all_exact'] and r['flex_exact']) for r in batch),
              '7th@4', [(r['group_counts'], r['carry_dim'], r['carry_floor'], r['flex_floor'], r['all_floor'],
                         r['actual_full']) for r in h4 if r['finalized'] == 7])
    with (WORK / 'rank_cuts.csv').open('w') as out:
        writer = csv.DictWriter(out, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


if __name__ == '__main__':
    main()

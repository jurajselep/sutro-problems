"""Optimize physical quadratic ports under rank and residual fingerprint constraints."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
import sys

from ortools.sat.python import cp_model

ATTEMPTS = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0264_*/work"))))
from rank_components import build, component_floor, form_rank, window
from rank_ports import OUTPUT_MASKS, signature
from window_probe import rank_mod

signature = cache(signature)


def rank_compatible(left, right, result):
    return all(abs(a - b) <= c <= a + b for a, b, c in zip(left, right, result))


def group_masks(groups):
    """Keep the independent pivot coordinates introduced by each rank class."""
    pivots = {}
    masks = {}
    for rank, targets in sorted(groups.items()):
        mask = 0
        for _, form in targets:
            while form:
                bit = form.bit_length() - 1
                if bit in pivots:
                    form ^= pivots[bit]
                else:
                    pivots[bit] = form
                    mask |= 1 << bit
                    break
        masks[rank] = mask
    return masks


def prepare(trace, start, stop, selected_ranks):
    _, states, args, kinds, dsts, quad, ends = trace
    boundary, fresh, groups, _ = window(states, args, kinds, dsts, quad, ends, start, stop)
    ids = [states[start][a] for a, _ in boundary] + list(fresh)
    roots = [(0, q) for _, q in boundary] + [(t, q) for t, (_, q) in fresh.items()]
    targets = sorted((t, quad[t]) for group in groups.values() for t, _ in group)
    _, deadlines = component_floor(roots, targets)
    deadline = {ids[i]: t for i, t in deadlines.items()}
    merges = {t: component_floor(roots, targets[:i+1])[0]
              for i, (t, _) in enumerate(targets)}
    carried = {v: quad[v] for v in states[start].values()}
    for step in range(start + 1, stop + 1):
        carried[step] = 0
        if kinds[step] != "mul":
            for v, _ in args[step]:
                carried[step] ^= carried[v]
    assert all(carried[t] == q for group in groups.values() for t, q in group)
    masks = group_masks(groups)
    mask = sum(masks.values())
    residuals = [q for group in groups.values() for _, q in group]
    assert rank_mod([], residuals) == rank_mod([], (q & mask for q in residuals)) == mask.bit_count()
    if selected_ranks is not None:
        mask = sum(masks.get(rank, 0) for rank in set(selected_ranks))
    return groups, carried, mask, deadline, merges


def options(trace, cut, stop, prepared, feature):
    _, states, args, kinds, _, quad, _ = trace
    groups, carried, mask, deadline, merges = prepared
    ordinary = {v: signature(quad[v], OUTPUT_MASKS) for v in carried}
    tags = {v: (form_rank(c), form_rank(quad[v] ^ c)) for v, c in carried.items()}
    fingerprints = {v: (c & mask, (quad[v] ^ c) & mask) for v, c in carried.items()}
    roots_credited = set()
    merges_counted = 0
    for step in range(cut + 1, stop + 1):
        if kinds[step] == "mul":
            continue
        # Nonzero ordinary outputs suffice for the baseline. Include tagged
        # cancellations as well so either tag is checked even if their sum is zero.
        if not quad[step] and not carried[step]:
            continue
        resident = [(v, a) for a, v in states[step - 1].items()]
        if kinds[step] == "copy":
            pairs = (((v, a),) for v, a in resident)
        else:
            pairs = combinations_with_replacement(resident, 2)
        old, new = [], []
        for ports in pairs:
            parents = [v for v, _ in ports]
            if len(parents) == 1:
                v, = parents
                if ordinary[v] != ordinary[step]:
                    continue
                rank_ok = tags[v] == tags[step]
                bits_ok = fingerprints[v] == fingerprints[step]
            else:
                a, b = parents
                if not rank_compatible(ordinary[a], ordinary[b], ordinary[step]):
                    continue
                rank_ok = rank_compatible(tags[a], tags[b], tags[step])
                bits_ok = all(
                    x ^ y == z for x, y, z in zip(fingerprints[a], fingerprints[b], fingerprints[step]))
            charged = tuple(sorted((v, a) for v, a in ports if quad[v]))
            old.append(charged)
            if (feature == "bits" or rank_ok) and (feature == "rank" or bits_ok):
                new.append(charged)
        actual = tuple(sorted((v, a) for v, a in args[step] if quad[v]))
        assert actual in new, (step, actual)
        roots_credited.update(v for v, _ in actual if step <= deadline.get(v, 0))
        merges_counted += int(len(actual) == 2 and actual[0] != actual[1])
        assert merges_counted >= merges.get(step, 0)
        yield step, set(old), set(new)
    assert roots_credited == deadline.keys()


def optimize(per_gate, threshold, deadline, merges, *, tagged):
    model = cp_model.CpModel()
    cheap, expensive, binary = [], [], []
    mandatory = defaultdict(list)
    for step, old, new in per_gate:
        signatures = set()
        for ports in new if tagged else old:
            count = sum(a <= threshold for _, a in ports)
            credit = tuple(sorted({v for v, _ in ports if step <= deadline.get(v, 0)}))
            signatures.add((count, len(ports) - count, credit, len(ports) == 2
                            and ports[0] != ports[1]))
        choices = []
        for c, e, credit, merge in sorted(signatures):
            key = model.new_bool_var(f"gate{step}_{len(choices)}")
            choices.append(key)
            cheap.append(c * key)
            expensive.append(e * key)
            if merge:
                binary.append(key)
            for v in credit:
                mandatory[v].append(key)
        model.add_exactly_one(choices)
        if step in merges:
            model.add(sum(binary) >= merges[step])
    for v in deadline:
        model.add_bool_or(mandatory[v])
    low, high = sum(cheap), sum(expensive)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = 3
    solver.parameters.random_seed = 325
    objectives = (low, high, low + high, low + 2*high)
    floors = []
    for objective in objectives:
        model.minimize(objective)
        status = solver.solve(model)
        assert status == cp_model.OPTIMAL, solver.status_name(status)
        floors.append(solver.value(objective))
    return floors


def probe(path, cuts, thresholds, feature, selected_ranks):
    trace = build(path)
    cost, _, args, _, _, quad, ends = trace
    finals = [0, *sorted(ends)]
    for i in cuts:
        start, stop = finals[i], finals[-1]
        prepared = prepare(trace, start, stop, selected_ranks)
        groups, carried, mask, deadline, merges = prepared
        gates = list(options(trace, start, stop, prepared, feature))
        for tier in thresholds:
            old = optimize(gates, tier, deadline, merges, tagged=False)
            new = optimize(gates, tier, deadline, merges, tagged=True)
            actual = [sum(bool(quad[v]) and ((a > tier) == high)
                          for step in range(start + 1, stop + 1) for v, a in args[step])
                      for high in (False, True)]
            c, e = actual
            assert all(a <= b <= x for a, b, x in zip(old, new, (c, e, c + e, c + 2*e)))
            ranks = {r: len(group) for r, group in sorted(groups.items())}
            print(path.name, cost, "cut", i, "tier", tier, "ranks", ranks, "pivots",
                  mask.bit_count(), "baseline", old, "tagged", new, "actual", actual, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--cuts", nargs="+", type=int, default=[7, 11, 15])
    parser.add_argument("--tiers", nargs="+", type=int, default=[4, 16, 25])
    parser.add_argument("--feature", choices=("rank", "bits", "both"), default="both")
    parser.add_argument("--ranks", nargs="+", type=int)
    cli = parser.parse_args()
    for path in cli.paths:
        probe(path, cli.cuts, cli.tiers, cli.feature, cli.ranks)

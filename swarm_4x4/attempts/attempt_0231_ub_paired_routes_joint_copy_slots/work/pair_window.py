"""Enumerate simultaneous capture insertions after coalescing a replica pair."""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
import random
import sys
import time

import numpy as np

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob('attempt_0119*/work'))))
from coalesce import ea, graph, moves, rewrite, valid
from compact import order_proposals
from exchange import CutPrices, SCALE


@dataclass(frozen=True)
class Capture:
    value: int
    gap: int
    consumers: tuple
    end: int
    move: int | None = None
    returned: tuple = ()


def menu(program, prices, merged_root, lo, hi, radius, reuse):
    roots, uses = graph(program)
    groups = defaultdict(list)
    # Each original cut is taken consistently either before or after all
    # insertions at that cut. Ignoring the extra intermediate cuts relaxes capacity.
    for v in range(prices.n):
        if roots[v] == merged_root or prices.birth[v] > hi + radius or prices.end[v] <= lo - radius:
            continue
        eligible = tuple(u for u in uses[v] if u[0] < prices.n and u[0] - 31 >= lo - radius)
        for count in range(1, len(eligible) + 1):
            for subset in combinations(eligible, count):
                first = min(u[0] - 32 for u in subset)
                end = max(u[0] - 31 for u in subset)
                old_end = max((u[0] - 31 for u in set(uses[v]) - set(subset)), default=prices.birth[v])
                gaps = np.arange(max(prices.birth[v], lo - radius), min(first, hi + radius) + 1)
                if not len(gaps):
                    continue
                delta = []
                for prefix, baseline in zip(prices.prefixes, prices.priced_values):
                    for before in (0, 1):
                        cut = gaps + before
                        source = (prefix[np.maximum(cut, old_end)] - prefix[prices.birth[v]]
                                  + SCALE * (prices.reads[v] - count + 1) * prices.tiers)
                        target = prefix[end] - prefix[cut] + SCALE * count * prices.tiers
                        delta.append(source.min(axis=1) + target.min(axis=1) - baseline[v])
                for gap, vector in zip(gaps, np.asarray(delta).T):
                    groups[roots[v]].append((Capture(v, int(gap), subset, end), vector))
    if reuse:
        for op in program.ops:
            if op.code != 'copy' or roots[op.dest] == merged_root or not uses[op.dest]:
                continue
            v, = op.srcs
            old = op.dest - 32
            end = prices.end[op.dest]
            first = min(u[0] - 32 for u in uses[op.dest])
            remaining = set(uses[v]) - {(op.dest, 0)}
            old_end = max((u[0] - 31 for u in remaining), default=prices.birth[v])
            first_gap = max(prices.birth[v], lo - radius)
            last_gap = min(first, hi + radius, len(program.ops) - 1)
            gaps = np.array([g for g in range(first_gap, last_gap + 1) if g not in (old, old + 1)])
            if not len(gaps):
                continue
            delta = []
            for prefix, baseline in zip(prices.prefixes, prices.priced_values):
                for before in (0, 1):
                    cut = gaps + before
                    source = (prefix[np.maximum(cut, old_end)] - prefix[prices.birth[v]]
                              + SCALE * prices.reads[v] * prices.tiers)
                    target = prefix[end] - prefix[cut] + SCALE * prices.reads[op.dest] * prices.tiers
                    delta.append(source.min(axis=1) + target.min(axis=1) - baseline[v] - baseline[op.dest])
            for gap, vector in zip(gaps, np.asarray(delta).T):
                groups[roots[v]].append((Capture(v, int(gap), (), end, op.dest), vector))
    return groups


def repartitions(program, prices, merged_root, lo, hi, radius):
    roots, uses = graph(program)
    groups = defaultdict(list)
    for op in program.ops:
        if op.code != 'copy' or roots[op.dest] == merged_root:
            continue
        v, = op.srcs
        previous_target = set(uses[op.dest])
        previous_source = set(uses[v]) - {(op.dest, 0)}
        pool = sorted(u for u in previous_target | previous_source if u[0] < prices.n)
        # Keep terminal reads on their original resident copy.
        terminal_target = previous_target - set(pool)
        if len(pool) < 2:
            continue
        for count in range(1, len(pool) + 1):
            for selected in combinations(pool, count):
                target_uses = set(selected) | terminal_target
                if target_uses == previous_target:
                    continue
                source_uses = (previous_target | previous_source) - target_uses
                first = min(u[0] - 32 for u in target_uses)
                end = max(u[0] - 31 for u in target_uses)
                source_end = max((u[0] - 31 for u in source_uses), default=prices.birth[v])
                gaps = np.arange(max(prices.birth[v], lo - radius),
                                 min(first, hi + radius, len(program.ops) - 1) + 1)
                if not len(gaps) or end <= lo - radius:
                    continue
                delta = []
                for prefix, baseline in zip(prices.prefixes, prices.priced_values):
                    for before in (0, 1):
                        cut = gaps + before
                        source = (prefix[np.maximum(cut, source_end)] - prefix[prices.birth[v]]
                                  + SCALE * (len(source_uses) + 1) * prices.tiers)
                        target = prefix[end] - prefix[cut] + SCALE * len(target_uses) * prices.tiers
                        delta.append(source.min(axis=1) + target.min(axis=1) - baseline[v] - baseline[op.dest])
                sent = tuple(sorted(target_uses - previous_target))
                returned = tuple(sorted(previous_target - target_uses))
                for gap, vector in zip(gaps, np.asarray(delta).T):
                    capture = Capture(v, int(gap), sent, end, op.dest, returned)
                    groups[roots[v]].append((capture, vector))
    return groups


def feasible_pairs(groups, prices, lo, hi, cap, counts, reuse, repartition):
    offsets = np.repeat(prices.offsets, 2)
    for left, right in combinations(groups.values(), 2):
        after = np.array([d for _, d in right])
        near_b = np.array([c.gap <= hi and c.end > lo for c, _ in right])
        is_move = np.array([c.move is not None for c, _ in right])
        changed = np.array([c.move is not None and bool(c.consumers or c.returned) for c, _ in right])
        for a, delta in left:
            near_a = a.gap <= hi and a.end > lo
            eligible = np.ones(len(right), dtype=bool) if near_a else near_b
            if reuse and a.move is None:
                eligible = eligible & is_move
            if repartition and not (a.move is not None and (a.consumers or a.returned)):
                eligible = eligible & changed
            if not eligible.any():
                continue
            bound = np.max(after + (offsets + delta), axis=1)
            counts['pairs'] += int(eligible.sum())
            counts['pairs with bound <=664'] += int((eligible & (bound <= 664 * SCALE)).sum())
            for i in np.flatnonzero(eligible & (bound <= cap * SCALE)):
                yield int(bound[i]), a, right[i][0]


def insert_pair(program, a, b):
    gaps = defaultdict(list)
    redirects = {}
    removed = {c.move for c in (a, b) if c.move is not None}
    extra = 32 + len(program.ops)
    for dest, capture in enumerate((a, b), extra):
        if capture.move is not None:
            dest = capture.move
        gaps[capture.gap].append(ea.SSAOp('copy', dest, (capture.value,)))
        redirects.update((user, dest) for user in capture.consumers)
        redirects.update((user, capture.value) for user in capture.returned)
    positions = []
    ops = []
    for idx, op in enumerate(program.ops):
        for copy in gaps[idx]:
            positions.append(32 + len(ops))
            ops.append(copy)
        if op.dest in removed:
            continue
        operands = tuple(redirects.get((op.dest, j), value) for j, value in enumerate(op.srcs))
        ops.append(ea.SSAOp(op.code, op.dest, operands))
    result = valid(ops, program.outputs)
    assert result is not None
    return result, positions


def seed_merges(base, compact, rng):
    roots, _ = graph(base)
    for a, b, gap, source, first in moves(base):
        if gap >= first - 2:
            yield (a,b,gap,('fixed',)), roots[a], rewrite(base,a,b,gap,source), first
    if compact:
        options = list(order_proposals(base, 1))
        rng.shuffle(options)
        for move, program in options:
            yield move, roots[move[0]], program, move[2]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('seeds', nargs='+')
    parser.add_argument('--seconds', type=float, default=70)
    parser.add_argument('--radius', type=int, default=5)
    parser.add_argument('--cap', type=int, default=665)
    parser.add_argument('--compact', action='store_true')
    parser.add_argument('--reuse', action='store_true')
    parser.add_argument('--repartition', action='store_true')
    parser.add_argument('--label', default='pair')
    args = parser.parse_args()
    deadline = time.monotonic() + args.seconds
    counts = Counter()
    rank = None
    best_score = args.cap
    seen = set()
    priced_traces = set()
    rng = random.Random(231)
    for seed in args.seeds:
        ir = (WORK/f'{seed}.ir').read_text()
        assert ea.verify_and_score_ir(ir) == 665
        base, base_addr = ea.parse_ir_to_ssa(ir)
        _, before, after, _, _, _ = ea.extract_liveness_and_cliques(base)
        for move, root, program, first in seed_merges(base, args.compact, rng):
            if time.monotonic() > deadline:
                break
            if program is None or tuple(program.ops) in seen:
                continue
            a, b, gap, _ = move
            # Following coalescence the old capture's position is shifted by
            # any deleted earlier copy. Anchor on the original cheapest copy.
            old = min((a, b), key=lambda v: base_addr[v])
            lo = old - 32 - int(old == b)
            hi = max(lo, first - 1)
            seen.add(tuple(program.ops))
            assignment, baseline, exact = ea.solve_tier_exact(program, cutoff=670, max_tier=8)
            counts['merged', baseline, exact] += 1
            if assignment is None:
                continue
            prices = CutPrices(program, assignment)
            groups = menu(program, prices, root, lo, hi, args.radius, args.reuse)
            if args.repartition:
                for competitor, edits in repartitions(program, prices, root, lo, hi, args.radius).items():
                    groups[competitor].extend(edits)
            counts['placements'] += sum(map(len, groups.values()))
            candidates = sorted(feasible_pairs(groups, prices, lo, hi, best_score, counts,
                                               args.reuse, args.repartition),
                                key=lambda x: (x[0], abs(x[1].gap-lo)+abs(x[2].gap-lo)))
            counts['survivors'] += len(candidates)
            for bound, left, right in candidates:
                if time.monotonic() > deadline or bound > best_score * SCALE:
                    break
                routed, inserted = insert_pair(program, left, right)
                reads = tuple(routed.ops)
                if reads in priced_traces:
                    continue
                priced_traces.add(reads)
                layout, score, optimal = ea.solve_tier_exact(routed, cutoff=best_score+1, max_tier=8)
                counts['allocator', score, optimal, bool(layout)] += 1
                if layout is None:
                    continue
                _, birth, end, _, _, _ = ea.extract_liveness_and_cliques(routed)
                new_ranks = tuple((layout[v], birth[v], end[v]) for v in inserted)
                old_cut = lo + sum(c.gap <= lo for c in (left, right))
                old_cut -= sum(c.move is not None and c.move - 32 < lo for c in (left, right))
                cheap = [addr for addr, start, stop in new_ranks if start <= old_cut < stop]
                target_rank = (int(1 in cheap), len(cheap), 1)
                if rank is None or score < best_score or score == best_score and target_rank > rank:
                    assert score * SCALE >= bound
                    output = ea.emit_ir_from_ssa(routed, layout)
                    assert ea.verify_and_score_ir(output) == score
                    print('witness', seed, move, root, (base_addr[a], base_addr[b]),
                          (before[a], after[a], before[b], after[b]), (lo,hi,gap),
                          left, right, (graph(program)[0][left.value], graph(program)[0][right.value]),
                          new_ranks, old_cut, score, optimal, bound/SCALE, target_rank, flush=True)
                    (WORK/f'{args.label}.ir').write_text(output)
                    best_score, rank = score, target_rank
                    if score < 665:
                        break
            if len(seen) <= 10 or len(seen) % 20 == 0:
                print('progress', len(seen), len(priced_traces), dict(counts), flush=True)
            if best_score < 665 and rank:
                break
        if best_score < 665 and rank or time.monotonic() > deadline:
            break
    print('summary', len(seen), len(priced_traces), best_score if rank else 'no witness', dict(counts), flush=True)


if __name__ == '__main__':
    main()

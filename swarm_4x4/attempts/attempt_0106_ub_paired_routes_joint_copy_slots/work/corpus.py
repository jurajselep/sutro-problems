"""Find fixed arithmetic seed variants and price late two-hop routes on them."""
import argparse
from collections import Counter
from math import isqrt
from pathlib import Path
import random
import time

from price import Screen, SCALE
from relay import ea, input_routes, trace, HERE, ATTEMPTS


def signature(prog):
    tags = ea.decompile_semantics(prog)
    return tuple((o.code, tags[o.dest], tuple(sorted(tags[s] for s in o.srcs)))
                 for o in prog.ops if o.code != 'copy')


def seeds():
    control, _ = ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    sig = signature(control)
    seen = {sig}
    candidates = []
    paths = []
    for number in (48, 60, 62, 75, 76, 79, 87, 94, 97, 99, 100, 102, 104):
        for folder in ATTEMPTS.glob(f'attempt_{number:04d}_ub_*'):
            paths.extend(sorted((folder/'work').glob('*.ir')))
            paths.extend(sorted((folder/'candidate').glob('*.ir')))
    random.Random(106).shuffle(paths)
    for path in paths:
        try:
            s = path.read_text()
            _, ops, outputs = ea.mm._parse(s)
            cost = sum(isqrt(a - 1) + 1 for opcode, operands in ops for a in
                       (operands if len(operands) == 2 and opcode != 'copy' else operands[1:]))
            cost += sum(isqrt(a - 1)+1 for a in outputs)
            if cost > 667:
                continue
            prog, _ = ea.parse_ir_to_ssa(s)
            key = signature(prog)
        except (ValueError, KeyError, TypeError):
            continue
        if key in seen:
            continue
        seen.add(key)
        dist = sum(a != b for a, b in zip(key, sig))
        candidates.append((cost, dist, path, prog))
    return candidates


def run(shard, workers, nseeds, finalists, only_gain, changed_partition, all_nodes):
    src = seeds()
    # Alternate between close and far basins within each seed cost.
    near = sorted(src, key=lambda row: (row[0], row[1]))
    far = sorted(src, key=lambda row: (row[0], -row[1]))
    pathset = set()
    chosen = []
    for pair in zip(near, far):
        for item in pair:
            if item[2] not in pathset:
                chosen.append(item)
                pathset.add(item[2])
    print('pool', len(src), flush=True)
    counts = Counter()
    best = 665
    quality = ()
    start = time.monotonic()
    for idx, (score, dist, path, program) in enumerate(chosen[:nseeds]):
        if idx % workers != shard:
            continue
        model = Screen(program, 7)
        roots = (1, 3, 4, 6, 7, 11, 12, 15, 23, 27, 28, 29, 30, 31)
        n, ranked = model.ranked(roots, min(best, 664) if only_gain else best, late=2,
                                 requires_original=all_nodes)
        original_partitions = {}
        for root in roots:
            names = [root] + [program.ops[pos].dest for pos in model.copies[root]]
            original_partitions[root] = tuple(names.index(program.ops[pos].srcs[arg])
                                               for pos, arg in model.uses[root])
        counts['placements'] += n
        attempts = 0
        for bound, move, _ in ranked:
            r, i, j, part = move
            arith_gap = sum(op.code != 'copy' for op in program.ops[i:j])
            if not only_gain and not arith_gap:
                continue
            if changed_partition and part == original_partitions[r]:
                continue
            if attempts >= finalists:
                break
            attempts += 1
            routed = trace(program, model.roots, model.copies, model.uses, *move)
            addr, cost, exact = ea.solve_tier_exact(routed, cutoff=min(best+1, 665) if only_gain else best+1)
            assert cost * SCALE >= bound
            counts['allocated' if addr else 'unresolved' if cost >= 10**9 else 'cutoff'] += 1
            if addr:
                _, copies, _ = input_routes(routed)
                route = [addr[r]] + [addr[routed.ops[k].dest] for k in copies[r]]
                tiers = list(map(ea.addr_cost, route))
                rank = (len(set(tiers)), len(set(part)), tiers[0] > tiers[1] > tiers[2], arith_gap)
                if cost < best or not quality or rank > quality:
                    ir = ea.emit_ir_from_ssa(routed, addr)
                    assert ea.verify_and_score_ir(ir) == cost
                    best, quality = cost, rank
                    kind = 'three' if all_nodes else 'repartition' if changed_partition else str(int(only_gain))
                    target = HERE / f'corpus_{shard}_{kind}.ir'
                    target.write_text(ir)
                    print('witness', cost, exact, path, move, 'addresses', route,
                          'arithmetic gap', arith_gap, 'rank', rank, flush=True)
        print('seed', idx, score, dist, path, n, len(ranked), attempts, dict(counts),
              'elapsed', round(time.monotonic()-start, 2), flush=True)
    print('done', best, quality, dict(counts), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--shard', type=int, default=0)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--nseeds', type=int, default=24)
    p.add_argument('--finalists', type=int, default=50)
    p.add_argument('--only-gain', action='store_true')
    p.add_argument('--changed-partition', action='store_true')
    p.add_argument('--all-nodes', action='store_true')
    a = p.parse_args()
    run(a.shard, a.workers, a.nseeds, a.finalists, a.only_gain, a.changed_partition, a.all_nodes)

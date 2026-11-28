"""Joint exact-coloring search over three input routes, with rational price filtering."""
import argparse
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import random
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parents[1].glob('attempt_0213*/work'))))
from paired_price import Screen, SCALE, collect, priced_routes, np
from probe import ea, input_routes, rebuild


def cheap_options(screen, root, hops, radius):
    vectors, deltas = collect(priced_routes(screen, root, hops, 'relay-served', radius))
    return [(tuple(map(int, v[1:1+hops])), tuple(map(int, v[-4:]))) for v in vectors], deltas


def narrow(screen, cap, menus):
    """Remove choices unable to satisfy one of the rational prices."""
    counts = [len(m[0]) for m in menus]
    while all(len(rows) for rows, _ in menus):
        minima = [prices.min(axis=0) for _, prices in menus]
        base = np.array(screen.offsets) + sum(minima)
        reduced = []
        for (rows, prices), minimum in zip(menus, minima):
            mask = (prices + base - minimum <= cap * SCALE).all(axis=1)
            reduced.append(([rows[i] for i in np.flatnonzero(mask)], prices[mask]))
        sizes = [len(m[0]) for m in reduced]
        if sizes == counts:
            return reduced
        counts, menus = sizes, reduced
    return menus


def join(screen, cap, menus):
    menus = narrow(screen, cap, menus)
    print('after independent price filters', [len(m[0]) for m in menus], flush=True)
    if not all(len(m[0]) for m in menus):
        return []
    (routes_a, cost_a), (routes_b, cost_b), (routes_c, cost_c) = menus
    results = []
    pending = cost_b + screen.offsets
    for a, ca in enumerate(cost_a):
        partial = pending + ca
        can_use = (partial + cost_c.min(axis=0) <= cap * SCALE).all(axis=1)
        for b in np.flatnonzero(can_use):
            bound = (partial[b] + cost_c).max(axis=1)
            for c in np.flatnonzero(bound <= cap * SCALE):
                results.append((int(bound[c]), (routes_a[a], routes_b[b], routes_c[c])))
    return results


def describe(program, addr, r):
    _, copies, uses = input_routes(program)
    nodes = [r] + [program.ops[i].dest for i in copies[r]]
    route = [addr[v] for v in nodes]
    tiers = tuple(map(ea.addr_cost, route))
    part = tuple(nodes.index(program.ops[i].srcs[j]) for i, j in uses[r])
    between = sum(i.code != 'copy' for i in program.ops[copies[r][0]+1:copies[r][1]])
    return route, tiers, part, between


def main():
    start = time.monotonic()
    ap = argparse.ArgumentParser()
    ap.add_argument('--roots', type=int, nargs=3, default=(30,31,29))
    ap.add_argument('--cap', type=int, default=665)
    ap.add_argument('--radius', type=int, default=140)
    ap.add_argument('--fixed', action='store_true')
    ap.add_argument('--original', action='store_true')
    ap.add_argument('--limit', type=int, default=4000)
    ap.add_argument('--label', default='triple')
    ap.add_argument('--ir', type=Path, default=HERE/'control.ir')
    args = ap.parse_args()
    p,_ = ea.parse_ir_to_ssa(args.ir.read_text())
    screen = Screen(p, 8)
    roots = args.roots
    h, d = cheap_options(screen, roots[0], 2, args.radius)
    if args.fixed:
        inds = [h.index(((98,106),(1,1,2,2))), h.index(((102,106),(0,1,2,2)))]
    else:
        inds = [i for i, (gaps, part) in enumerate(h)
                if sum(k == 2 for k in part) >= 2
                and (not args.original or 0 in part)
                and any(op.code != 'copy' for op in p.ops[gaps[0]:gaps[1]])]
    menus = [([h[i] for i in inds], d[inds])]
    for root in roots[1:]:
        a, b = cheap_options(screen, root, 0, args.radius)
        c, d = cheap_options(screen, root, 1, args.radius)
        menus.append((a+c, np.concatenate((b,d))))
    print('raw sizes', [len(m[0]) for m in menus], 'offsets',np.array(screen.offsets)/SCALE, flush=True)
    results = join(screen, args.cap, menus)
    rng = random.Random(280)
    rng.shuffle(results)
    results.sort(key=lambda row: (row[0], -len(set(row[1][0][1]))))
    print('projected survivors',len(results),flush=True)
    seen = set()
    best = args.cap
    rank = ()
    counts = Counter()
    for lower, changes in results:
        if lower > best * SCALE or len(seen) >= args.limit:
            break
        edits = dict(zip(roots, changes))
        use_all_orders = len({g for gaps, _ in changes for g in gaps}) < sum(len(gaps) for gaps, _ in changes)
        for order in permutations(roots) if use_all_orders else (roots,):
            q = rebuild(p, {r: edits[r] for r in order})
            assert q is not None
            key = tuple(q.ops)
            if key in seen:
                continue
            seen.add(key)
            addr, cost, exact = ea.solve_tier_exact(q, cutoff=best+1, max_tier=8, time_limit=0.7)
            assert cost * SCALE >= lower
            if not addr:
                counts['unresolved' if cost >= 10**9 else 'cutoff'] += 1
                continue
            counts[cost,exact] += 1
            route, tiers, part, between = describe(q, addr, roots[0])
            quality = (between>0, tiers[0]>tiers[1]>tiers[2], len(set(part)), len(set(tiers)), between)
            if not rank or cost < best or (cost == best and quality > rank):
                ir = ea.emit_ir_from_ssa(q, addr)
                assert ea.verify_and_score_ir(ir)==cost
                (HERE/f'{args.label}.ir').write_text(ir)
                print('witness',cost,exact,edits,route,tiers,part,between,'price',lower/SCALE,flush=True)
                rank,best=quality,cost
    print('summary', len(seen), best if rank else None, dict(counts),
          'seconds',round(time.monotonic()-start,2),flush=True)


if __name__ == '__main__':
    main()

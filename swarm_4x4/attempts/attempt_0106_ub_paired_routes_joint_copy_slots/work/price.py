"""Dual screen for two-hop routes at any original instruction gap."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from relay import ea, input_routes, trace, HERE

SCALE = 1 << 18


class Screen:
    def __init__(self, program, tiers):
        self.program = program
        self.roots, self.copies, self.uses = input_routes(program)
        n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(program)
        self.T = tiers
        self.tier = np.arange(1, tiers + 1, dtype=np.int64)
        m = len(program.ops)
        self.m = m
        gaps = m + 1
        self.b = np.array(birth, dtype=np.int64)
        self.e = np.array(end, dtype=np.int64)
        self.r = np.array(reads, dtype=np.int64)
        self.by_root = [[v for v in range(n) if self.roots.get(v) == root] for root in range(32)]
        live = (self.b[None, :] <= np.arange(gaps)[:, None]) & (self.e[None, :] > np.arange(gaps)[:, None])
        cut, val = np.nonzero(live)
        bounds = np.tile(2 * self.tier - 1, gaps)
        cols = (val[:, None] * tiers + self.tier - 1).ravel()
        eq = coo_matrix((np.ones(n * tiers), (np.repeat(np.arange(n), tiers), np.arange(n * tiers))),
                        shape=(n, n * tiers)).tocsc()
        ub = coo_matrix((np.ones(len(cols)), ((cut[:, None] * tiers + self.tier - 1).ravel(), cols)),
                        shape=(gaps*tiers, n * tiers)).tocsc()
        obj = (self.r[:, None] * self.tier).ravel()
        rng = np.random.default_rng(106)
        self.prefixes = []
        self.offsets = []
        self.fixed = []
        # All three price vectors give independent exact rational lower bounds.
        for jitter in (0, .035, .11):
            lp = linprog(obj + rng.uniform(-jitter, jitter, size=obj.size), A_ub=ub, b_ub=bounds,
                         A_eq=eq, b_eq=np.ones(n), bounds=(0, None), method="highs")
            assert lp.success
            p = np.rint(np.maximum(0, -lp.ineqlin.marginals) * SCALE).astype(np.int64)
            pref = np.vstack([np.zeros(tiers, dtype=np.int64), np.cumsum(p.reshape(gaps, tiers), axis=0)])
            val_min = np.min(pref[self.e] - pref[self.b] + SCALE * self.r[:, None] * self.tier, axis=1)
            self.prefixes.append(pref)
            self.offsets.append(int(val_min.sum() - p @ bounds))
            self.fixed.append(np.asarray([val_min[vs].sum() for vs in self.by_root]))

    def menu(self, root, requires_original=False, requires_overlap=False, late=2, maxspan=None):
        reads = np.array([pos for pos, _ in self.uses[root]], dtype=np.int64)
        for partition in product(range(3), repeat=len(reads)):
            if 1 not in partition or partition[-1] != 2 or partition.count(2) < late:
                continue
            if requires_original and 0 not in partition:
                continue
            if requires_overlap and tuple(sorted(partition)) == partition:
                continue
            p = np.array(partition)
            first_use = int(min(reads[p != 0]))
            second_use = int(min(reads[p == 2]))
            span = self.m if maxspan is None else maxspan
            i, j = np.meshgrid(np.arange(max(0, first_use-span), first_use+1),
                               np.arange(max(0, second_use-span), second_use+1), indexing="ij")
            ok = j >= i
            i, j = i[ok], j[ok]
            r0 = (reads[p == 0].max() + 1) if 0 in p else 0
            r1 = reads[p == 1].max() + 1
            r2 = reads[p == 2].max() + 1
            d0 = np.maximum(i, r0)
            d1 = np.maximum(j, r1)
            prices = []
            for pref, old in zip(self.prefixes, self.fixed):
                priced0 = pref[d0] + (partition.count(0)+1) * SCALE * self.tier
                priced1 = pref[d1] - pref[i] + (partition.count(1)+1) * SCALE * self.tier
                priced2 = pref[r2] - pref[j] + partition.count(2) * SCALE * self.tier
                prices.append(priced0.min(axis=1)+priced1.min(axis=1)+priced2.min(axis=1)-old[root])
            yield partition, i, j, np.array(prices).T

    def ranked(self, roots, ceiling, **opts):
        survivors = []
        n = 0
        # Several placements yield the exact same full SSA order after replacing the old route.
        seen = set()
        for root in roots:
            keep_prefix = np.r_[0, np.cumsum([k not in self.copies[root] for k in range(self.m)])]
            for part, i, j, delta in self.menu(root, **opts):
                n += len(i)
                bound = np.max(delta + self.offsets, axis=1)
                for k in np.flatnonzero(bound <= ceiling * SCALE):
                    a, b = int(i[k]), int(j[k])
                    key = root, int(keep_prefix[a]), int(keep_prefix[b]), part
                    if key in seen:
                        continue
                    seen.add(key)
                    survivors.append((int(bound[k]), (root, a, b, part), tuple(map(int, delta[k]))))
        return n, sorted(survivors)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("ir", type=Path)
    parser.add_argument("label")
    parser.add_argument("--limit", type=int, default=2000)
    parser.add_argument("--ceiling", type=int, default=665)
    parser.add_argument("--tiers", type=int, default=7)
    parser.add_argument("--roots", nargs="+", type=int)
    parser.add_argument("--all-nodes", action="store_true")
    parser.add_argument("--overlap", action="store_true")
    parser.add_argument("--late", type=int, default=2)
    args = parser.parse_args()
    start = time.monotonic()
    program, _ = ea.parse_ir_to_ssa(args.ir.read_text())
    model = Screen(program, args.tiers)
    n, ranked = model.ranked(args.roots or range(32), args.ceiling,
                             requires_original=args.all_nodes, requires_overlap=args.overlap, late=args.late)
    print("screen", n, "survived", len(ranked), "seconds", round(time.monotonic()-start, 3),
          "base", [round(v/SCALE, 5) for v in model.offsets], flush=True)
    best, rank = args.ceiling, ()
    counts = Counter()
    for bound, move, _ in ranked[:args.limit]:
        if bound > best * SCALE:
            break
        routed = trace(program, model.roots, model.copies, model.uses, *move)
        addr, cost, exact = ea.solve_tier_exact(routed, cutoff=best+1, max_tier=args.tiers)
        assert cost * SCALE >= bound
        if addr is None:
            counts["unresolved" if cost >= 10**9 else "cutoff"] += 1
            continue
        counts[(cost, exact)] += 1
        root, i, j, part = move
        _, copies, _ = input_routes(routed)
        route = [addr[root]]+[addr[routed.ops[k].dest] for k in copies[root]]
        gap = sum(o.code != "copy" for o in program.ops[i:j])
        tiers = list(map(ea.addr_cost, route))
        quality = (len(set(tiers)), len(set(part)), gap > 0, tiers[0]>tiers[1]>tiers[2], part.count(2), gap)
        if cost < best or not rank or quality > rank:
            best, rank = cost, quality
            ir = ea.emit_ir_from_ssa(routed, addr)
            assert ea.verify_and_score_ir(ir) == cost
            (HERE/f"{args.label}.ir").write_text(ir)
            print("witness", cost, exact, move, "addresses", route, "arith gap", gap,
                  "rank", quality, "bound", bound/SCALE, flush=True)
    print("done", best if rank else "no_witness", dict(counts), round(time.monotonic()-start, 3), flush=True)


if __name__ == "__main__":
    main()

"""Price alternate panel trees and jointly pack their addition cuts.

An integer capacity-price vector gives a valid lower bound for every schedule.
Prices are indexed into a common fixed-operation timeline, so each output
contributes independently until choices collide on the same addition slot.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from panel import Panel, ea, WORK

SCALE = 1024
TIERS = 8
STRIDE = 20
COST = SCALE * np.arange(1, TIERS + 1)
CAPS = 2 * np.arange(TIERS) + 1


class Timeline:
    def __init__(self, raw, outputs):
        self.panel = Panel(raw, outputs)
        self.pg, _ = ea.parse_ir_to_ssa(raw)
        sem = ea.decompile_semantics(self.pg)
        self.occurrences = defaultdict(list)
        self.times = {}
        self.control = {}
        self.unaffected = set(range(32))
        g = j = 0
        for op in self.pg.ops:
            tag, c, mask = sem[op.dest]
            if tag == "C" and c in outputs and op.code == "add":
                j += 1
                self.control[c, mask] = g * STRIDE + j
                self.occurrences[g].append(self.control[c, mask])
                t = self.control[c, mask]
            else:
                g += 1
                j = 0
                t = g * STRIDE
                if tag != "C" or c not in outputs:
                    self.unaffected.add(op.dest)
            self.times[op.dest] = t
        self.last = (g + 1) * STRIDE
        self.base = {c: (pairs, tuple(self.control[c, a | b] for a,b in pairs))
                     for c, (pairs, _) in self.panel.base.items()}
        self.fixed_intervals = self.intervals(self.pg, [self.times[o.dest] for o in self.pg.ops])
        self.price_prefixes = []
        self.constant = []

    def intervals(self, pg, op_times):
        n = 32 + len(pg.ops)
        start = np.zeros(n, dtype=int)
        end = np.zeros(n, dtype=int)
        reads = np.zeros(n, dtype=int)
        for op, t in zip(pg.ops, op_times):
            start[op.dest] = t
            for v in op.srcs:
                end[v] = t
                reads[v] += 1
        for v in pg.outputs:
            end[v] = self.last
            reads[v] += 1
        return start, end, reads

    def price(self, pg, op_times):
        start, end, reads = self.intervals(pg, op_times)
        n = len(start)
        clique_times = {}
        for t in [0] + op_times:
            live = tuple(np.flatnonzero((start <= t) & (t < end)))
            clique_times[live] = t
        maximal = []
        for live in sorted(clique_times, key=len, reverse=True):
            values = set(live)
            if not any(values <= other for other in maximal):
                maximal.append(values)
        rows, cols, limits, location = [], [], [], []
        for clique in maximal:
            live = sorted(clique)
            t = clique_times[tuple(live)]
            for tier, cap in enumerate(CAPS):
                if len(live) <= cap:
                    break
                cols.extend(v * TIERS + tier for v in live)
                rows.extend([len(limits)] * len(live))
                limits.append(cap)
                location.append((t, tier))
        aub = coo_matrix((np.ones(len(rows)), (rows, cols)),
                         shape=(len(limits), n * TIERS)).tocsc()
        columns = np.arange(n * TIERS)
        aeq = coo_matrix((np.ones(len(columns)), (np.repeat(np.arange(n), TIERS), columns)),
                         shape=(n, n * TIERS)).tocsc()
        lp = linprog((reads[:, None] * COST[None,:]).ravel(), A_ub=aub, b_ub=limits,
                     A_eq=aeq, b_eq=np.ones(n), bounds=(0,None), method="highs")
        assert lp.success
        prices = np.zeros((self.last + 1, TIERS), dtype=np.int64)
        for (t, tier), p in zip(location, lp.ineqlin.marginals):
            prices[t,tier] += max(0, round(-float(p)))
        prefix = np.vstack([np.zeros((1,TIERS),dtype=int), prices.cumsum(axis=0)])
        orig_start, orig_end, orig_reads = self.fixed_intervals
        ids = sorted(self.unaffected)
        const = np.min(orig_reads[ids,None] * COST[None,:]
                       + prefix[orig_end[ids]] - prefix[orig_start[ids]],axis=1).sum()
        const -= (prices.sum(axis=0) * CAPS).sum()
        dual = np.min(reads[:,None] * COST[None,:] + prefix[end] - prefix[start], axis=1).sum()
        dual -= (prices.sum(axis=0) * CAPS).sum()
        assert dual <= lp.fun + 1e-4
        if not any(np.array_equal(prefix, p) for p in self.price_prefixes):
            self.price_prefixes.append(prefix)
            self.constant.append(const)
        return dual / SCALE, lp.fun / SCALE

    def pack(self, state):
        ids = self.panel.ids.copy()
        events = [(t, op) for op in self.panel.fixed for t in [self.times[op.dest]]]
        for c,(pairs, times) in state.items():
            for j,((a,b), t) in enumerate(zip(pairs,times)):
                m = a | b
                ids[c,m] = self.pg.outputs[c] if m == 15 else 1000 + c*4 + j
                events.append((t, ea.SSAOp("add", ids[c,m], (ids[c,a],ids[c,b]))))
        events.sort(key=lambda e: e[0])
        op_times, ops = zip(*events)
        assert len(set(op_times)) == len(ops)
        return ea.canonicalize_ssa(ea.SSAProgram(list(ops), self.pg.outputs)), list(op_times)

    def slot_sets(self, c, pairs, band, wide):
        _, base_times = self.base[c]
        selected = []
        floor = self.panel.minimum[c,pairs]
        for j in range(3):
            g0 = base_times[j] // STRIDE
            gaps = set(range(max(floor[j], g0-band), min(self.last//STRIDE-1,g0+band)+1))
            gaps.update(range(floor[j],min(floor[j]+wide,self.last//STRIDE)))
            slots = []
            for g in sorted(gaps):
                occ = len(self.occurrences[g])
                slots.extend(g*STRIDE+s for s in range(1,max(occ+2,3)+1))
            selected.append(np.array(slots, dtype=np.int32))
        return selected

    def options(self, c, band, wide):
        all_times = []
        all_trees = []
        all_intervals = []
        for idx, pairs in enumerate(self.panel.trees[c]):
            domains = self.slot_sets(c, pairs, band, wide)
            a,b,d = (v.ravel() for v in np.meshgrid(*domains, indexing="ij"))
            valid = (a < b) & (b < d)
            times = np.stack((a[valid], b[valid], d[valid]),axis=1)
            if len(times) == 0:
                continue
            born = {m: np.full(len(times), self.panel.arrival[c,m]*STRIDE,dtype=np.int32)
                    for m in (1,2,4,8)}
            end = {}
            for k,(a,b) in enumerate(pairs):
                born[a | b] = end[a] = end[b] = times[:,k]
            end[15] = np.full(len(times),self.last,dtype=np.int32)
            keys = sorted(born)
            all_times.append(times)
            all_trees.append(np.full(len(times), idx, dtype=np.int8))
            all_intervals.append(np.stack([[born[m] for m in keys],
                                           [end[m] for m in keys]],axis=2))
        return tuple(np.concatenate(l,axis=0 if i != 2 else 1)
                     for i,l in enumerate((all_times, all_trees, all_intervals)))

    def opt_cost(self, intervals, d):
        pref = self.price_prefixes[d]
        birth = intervals[:,:,0]
        end = intervals[:,:,1]
        return np.min(COST + pref[end] - pref[birth], axis=2).sum(axis=0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor", type=Path, default=WORK/"control.ir")
    ap.add_argument("--panel", default="0,4,8,12")
    ap.add_argument("--band", type=int, default=3)
    ap.add_argument("--wide", type=int, default=2)
    ap.add_argument("--seconds", type=float, default=30)
    ap.add_argument("--iterations", type=int, default=0)
    ap.add_argument("--label", default="price")
    args = ap.parse_args()
    rng = random.Random(267)
    end = time.monotonic() + args.seconds
    raw = args.anchor.read_text()
    outputs = tuple(map(int,args.panel.split(",")))
    timeline = Timeline(raw, outputs)
    p = timeline.panel
    data = {c: timeline.options(c,args.band,args.wide) for c in outputs}
    print("options", {c:len(x[0]) for c,x in data.items()},flush=True)
    print("anchor dual",timeline.price(timeline.pg, list(timeline.times.values())),flush=True)
    costs = {c: [timeline.opt_cost(data[c][2],0)] for c in outputs}
    pressure = {}
    for c,(places,trees,_) in data.items():
        gaps = places // STRIDE
        pressure[c] = -(gaps.sum(axis=1) + gaps[:,2])
    seen = set()
    counts = Counter()
    best = 690
    best_area = 100_000
    tested = 0
    banks = []
    i = 0
    while time.monotonic() < end and (not args.iterations or i < args.iterations):
        i += 1
        if not banks or i % 7 == 0:
            # Choose a mixture of capacity-price vectors. The sum factors
            # over outputs and the exact max bound is evaluated after packing.
            weights = np.array([rng.random() ** 3 for _ in timeline.constant])
            if rng.random() < .40:
                weights[:] = 0
                weights[rng.randrange(len(weights))] = 1
            weights /= weights.sum()
            bank = {}
            for c, rows in costs.items():
                # Fewer unfinished sums correspond to larger merge area saved.
                rank = weights @ np.array(rows) - rng.choice((.5,1.,3.,8.))*pressure[c]
                order = np.argsort(rank,kind="stable")
                pick = []
                counts_by_tree = Counter()
                times,trees,_ = data[c]
                spots = set()
                for v in order:
                    signature = (int(trees[v]), *map(int,times[v]//STRIDE))
                    if counts_by_tree[int(trees[v])] >= 40:
                        continue
                    if signature in spots and rng.random() < .85:
                        continue
                    spots.add(signature)
                    counts_by_tree[int(trees[v])] += 1
                    pick.append(int(v))
                    if len(pick) == 100:
                        break
                bank[c] = pick
            banks.append(bank)
            if len(banks) > 8:
                banks.pop(0)
        staged = []
        bank = rng.choice(banks)
        for _ in range(64):
            selected = {}
            reserved = set()
            perm = list(outputs)
            rng.shuffle(perm)
            for c in perm:
                times = data[c][0]
                options = bank[c]
                chosen = None
                for _ in range(14):
                    v = options[min(len(options)-1,int(rng.expovariate(1/22)))]
                    if reserved.isdisjoint(times[v]):
                        chosen = v
                        break
                if chosen is None:
                    break
                selected[c] = chosen
                reserved.update(times[chosen])
            if len(selected) != len(outputs):
                continue
            state = {c:(p.trees[c][int(data[c][1][v])],tuple(map(int,data[c][0][v])))
                     for c,v in selected.items()}
            if all(state[c][0] == p.base[c][0] for c in outputs):
                continue
            bounds = np.array(timeline.constant)
            for c,v in selected.items():
                bounds += [row[v] for row in costs[c]]
            lower = max(bounds)
            counts["packed"] += 1
            if lower > min(665,best)*SCALE:
                counts["dual screened"] += 1
                continue
            state_cuts = {c:(pairs,tuple(g//STRIDE for g in gs)) for c,(pairs,gs) in state.items()}
            area, _, peak = p.pressure(state_cuts,0,0)
            staged.append((lower, area, peak, state))
        for lb, area, peak, state in sorted(staged,key=lambda row:row[:2])[:5]:
            pg, slots = timeline.pack(state)
            key = tuple(pg.ops)
            if key in seen:
                continue
            seen.add(key)
            place, score, exact = ea.solve_tier_exact(pg, cutoff=min(best+2,666),max_tier=8)
            tested += 1
            counts[(score, bool(place), exact)] += 1
            if place and (score,area) < (best,best_area):
                best,best_area = score,area
                raw_best = ea.emit_ir_from_ssa(pg,place)
                assert ea.verify_and_score_ir(raw_best) == best
                (WORK/(args.label+"_best.ir")).write_text(raw_best)
                print("best", i,best,exact,"area",p.baseline_area,area,"peak",peak,
                      "lower", lb/SCALE, "state",state,flush=True)
            # Learn a new capacity-price vector from a promising or screened
            # near miss and use it on future combinations.
            if i % 8 == 0 and len(timeline.constant) < 16:
                before = len(timeline.constant)
                dual, relaxed = timeline.price(pg,slots)
                assert relaxed + 1e-5 >= lb / SCALE
                if len(timeline.constant) > before:
                    for c in outputs:
                        costs[c].append(timeline.opt_cost(data[c][2],before))
                    print("dual", len(timeline.constant), dual, relaxed,flush=True)
            if time.monotonic() >= end:
                break
    np.savez_compressed(WORK/(args.label+"_prices.npz"),
                        prefixes=timeline.price_prefixes, constants=timeline.constant)
    print("done",i,tested,counts,flush=True)


if __name__ == "__main__":
    main()

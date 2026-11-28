"""Capacity-price cut generation over recorded tree/slot option columns."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import random
import time

import numpy as np
from ortools.sat.python import cp_model

from joint_prices import Timeline, SCALE, STRIDE, WORK, ea


def shortlist(timeline, data, limit, rng, mode):
    p = timeline.panel
    selected = {}
    for c, (slots, trees, intervals) in data.items():
        q, base = timeline.base[c]
        base = np.array(base)
        costs = timeline.opt_cost(intervals,0)
        cut_distance = np.abs(slots//STRIDE - base//STRIDE).sum(axis=1)
        pressure = (slots//STRIDE).sum(axis=1) + slots[:,2]//STRIDE
        scores = costs / SCALE + mode * cut_distance + rng.random() * pressure / 2000
        ranked = np.argsort(scores,kind="stable")
        pick = []
        shapes = Counter()
        gaps = Counter()
        for v in ranked:
            s = int(trees[v])
            loc = tuple(slots[v]//STRIDE)
            if shapes[s] >= limit or gaps[s,loc] >= 2:
                continue
            pick.append(int(v))
            shapes[s] += 1
            gaps[s,loc] += 1
        exact = np.flatnonzero(np.all(slots == base, axis=1) & (trees == p.trees[c].index(q)))
        assert len(exact) <= 1
        if len(exact) and exact[0] not in pick:
            pick.append(int(exact[0]))
        subset = np.array(pick)
        selected[c] = slots[subset], trees[subset], intervals[:,subset]
    return selected


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor", type=Path, default=WORK/"control.ir")
    ap.add_argument("--panel", default="0,4,8,12")
    ap.add_argument("--band", type=int, default=3)
    ap.add_argument("--wide", type=int, default=3)
    ap.add_argument("--limit", type=int, default=9)
    ap.add_argument("--seconds", type=float, default=40)
    ap.add_argument("--target", type=int, default=665)
    ap.add_argument("--packed", action="store_true")
    ap.add_argument("--feasibility", action="store_true")
    ap.add_argument("--warm", type=Path)
    ap.add_argument("--solve-seconds", type=float, default=10)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--mode", type=float, default=.18)
    ap.add_argument("--label", default="master")
    args = ap.parse_args()
    end = time.monotonic()+args.seconds
    rng = random.Random(267)
    raw = args.anchor.read_text()
    outputs = tuple(map(int,args.panel.split(",")))
    timeline = Timeline(raw, outputs)
    p = timeline.panel
    print("anchor dual",timeline.price(timeline.pg,list(timeline.times.values())),flush=True)
    opt = {c:timeline.options(c,args.band,args.wide) for c in outputs}
    if args.warm:
        bank = np.load(args.warm)
        for prefix, const in zip(bank["prefixes"],bank["constants"]):
            assert prefix.shape == timeline.price_prefixes[0].shape
            assert np.all(np.diff(prefix,axis=0)>=0)
            times = timeline.fixed_intervals
            from joint_prices import COST, CAPS
            ids = sorted(timeline.unaffected)
            verified = np.min(times[2][ids,None]*COST
                              + prefix[times[1][ids]]-prefix[times[0][ids]],axis=1).sum()
            verified -= (prefix[-1]*CAPS).sum()
            assert verified == const
            if not any(np.array_equal(prefix,p) for p in timeline.price_prefixes):
                timeline.price_prefixes.append(prefix)
                timeline.constant.append(const)
    costs = {c: np.stack([timeline.opt_cost(opt[c][2],d)
                         for d in range(len(timeline.constant))])
             for c in outputs}
    while True:
        minima = {c: rows.min(axis=1) for c,rows in costs.items()}
        remaining = args.target*SCALE - np.array(timeline.constant) - sum(minima.values())
        if np.any(remaining < 0):
            print("prefilter INFEASIBLE, independent lower bound",flush=True)
            return
        changed = False
        for c, rows in costs.items():
            keep = np.all(rows <= (remaining+minima[c])[:,None],axis=0)
            if not np.any(keep):
                print("prefilter INFEASIBLE, no choices",c,flush=True)
                return
            if not np.all(keep):
                changed = True
                costs[c] = rows[:,keep]
                slots, trees, intervals = opt[c]
                opt[c] = slots[keep],trees[keep],intervals[:,keep]
        if not changed:
            break
    if args.limit:
        opt = shortlist(timeline,opt,args.limit,rng,args.mode)
    print("options", {c:len(data[0]) for c,data in opt.items()},flush=True)
    model = cp_model.CpModel()
    vars = {(c,i):model.new_bool_var(f"pick_{c}_{i}") for c,(slots,_,_) in opt.items()
            for i in range(len(slots))}
    by_slot = defaultdict(list)
    tree_changes = []
    objective = []
    for c,(slots,trees,_) in opt.items():
        model.add_exactly_one(vars[c,i] for i in range(len(slots)))
        anchor_tree = p.trees[c].index(p.base[c][0])
        for i,row in enumerate(slots):
            var = vars[c,i]
            for t in row:
                by_slot[t].append(var)
            if int(trees[i]) != anchor_tree:
                tree_changes.append(var)
            gaps = row//STRIDE
            objective.append(int(6*(gaps.sum() + gaps[-1]))*var)
    model.add_bool_or(tree_changes)
    for x in by_slot.values():
        if len(x)>1:
            model.add_at_most_one(x)
    if args.packed:
        for t, xs in by_slot.items():
            if t % STRIDE > 1:
                model.add(sum(xs) <= sum(by_slot.get(t-1, ())))
    if not args.feasibility:
        model.maximize(sum(objective))

    def add_bound(d):
        rhs = args.target*SCALE - int(timeline.constant[d])
        terms = []
        for c,(_,_,intervals) in opt.items():
            scores = timeline.opt_cost(intervals,d)
            minimum = int(min(scores))
            rhs -= minimum
            terms.extend((int(x)-minimum)*vars[c,i] for i,x in enumerate(scores) if x>minimum)
        model.add(sum(terms) <= rhs)

    for d in range(len(timeline.constant)):
        add_bound(d)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = args.workers
    solver.parameters.random_seed = 267
    stats = Counter()
    best = (1000,100_000,100_000)
    seen = set()
    for j in range(10000):
        remaining = end - time.monotonic()
        if remaining <= 0:
            break
        solver.parameters.max_time_in_seconds = min(remaining,args.solve_seconds)
        status = solver.solve(model)
        stats[solver.status_name(status)] += 1
        if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
            print("master",j,solver.status_name(status),flush=True)
            break
        chosen = {c:next(i for i in range(len(opt[c][0])) if solver.value(vars[c,i]))
                  for c in outputs}
        model.add_bool_or([vars[c,i].Not() for c,i in chosen.items()])
        state = {c:(p.trees[c][int(opt[c][1][i])],tuple(map(int,opt[c][0][i])))
                 for c,i in chosen.items()}
        pg, times = timeline.pack(state)
        key = tuple(pg.ops)
        if key in seen:
            stats["duplicate"] += 1
            continue
        seen.add(key)
        old = len(timeline.constant)
        new_bound, lp = timeline.price(pg,times)
        if len(timeline.constant)>old:
            add_bound(old)
        if new_bound > args.target:
            stats["dual removed"] += 1
            continue
        place, score, exact = ea.solve_tier_exact(pg, cutoff=args.target+1,max_tier=8)
        stats[f"alloc {score} {bool(place)} {exact}"] += 1
        state_cuts = {c:(pairs,tuple(g//STRIDE for g in gs)) for c,(pairs,gs) in state.items()}
        area, _, peak = p.pressure(state_cuts,0,0)
        if place and (score,area,peak) < best:
            best = (score,area,peak)
            ir = ea.emit_ir_from_ssa(pg,place)
            assert ea.verify_and_score_ir(ir) == score
            (WORK/(args.label+"_best.ir")).write_text(ir)
            print("best", j,score,"area",p.baseline_area,area,"peak",peak,"state",state,flush=True)
            if score < 665:
                break
        if j % 20 == 0:
            print("progress",j,len(timeline.constant),stats,flush=True)
    np.savez_compressed(WORK/(args.label+"_prices.npz"),
                        prefixes=timeline.price_prefixes, constants=timeline.constant)
    print("done",len(seen),len(timeline.constant),stats,flush=True)


if __name__ == "__main__":
    main()

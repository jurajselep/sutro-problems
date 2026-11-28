"""Choose one DP profile per disjoint window with a shared exact tier coloring."""
import argparse
from collections import defaultdict
from pathlib import Path
import random

from ortools.sat.python import cp_model

from frontier_profiles import WORK, ea, mask, profiles, subset


def cuts(pg, order):
    counts = [0] * (32 + len(pg.ops))
    for v in pg.outputs:
        counts[v] += 1
    for op in pg.ops:
        for v in op.srcs:
            counts[v] += 1
    live = mask(v for v in range(32) if counts[v])
    yield live
    for index in order:
        op = pg.ops[index]
        for v in op.srcs:
            counts[v] -= 1
            if not counts[v]:
                live ^= 1 << v
        if counts[op.dest]:
            live |= 1 << op.dest
        yield live


def maximal(items):
    chosen = []
    for value in sorted(set(items), key=int.bit_count, reverse=True):
        if not any(subset(value, c) for c in chosen):
            chosen.append(value)
    return chosen


def ssa_ids(bits):
    while bits:
        digit = bits & -bits
        yield digit.bit_length() - 1
        bits ^= digit


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor", type=Path, default=WORK/"control.ir")
    ap.add_argument("--windows", required=True)
    ap.add_argument("--width", type=int, default=10)
    ap.add_argument("--band", type=int, default=5)
    ap.add_argument("--spine", type=int, default=0)
    ap.add_argument("--retain", type=int, default=24)
    ap.add_argument("--limit", type=float, default=30)
    ap.add_argument("--tier", type=int, default=7)
    ap.add_argument("--cap", type=int, default=664)
    ap.add_argument("--label", default="joint")
    args = ap.parse_args()

    ir = args.anchor.read_text()
    pg, addresses = ea.parse_ir_to_ssa(ir)
    life = ea.extract_liveness_and_cliques(pg)
    n, _, _, reads, _, _ = life
    tiers = [ea.addr_cost(addresses[v]) for v in range(n)]
    windows = tuple(sorted(tuple(map(int, w.split(":"))) for w in args.windows.split(",")))
    assert all(a[1] <= b[0] for a,b in zip(windows, windows[1:]))
    baseline = tuple(range(len(pg.ops)))
    baseline_cuts = list(cuts(pg, baseline))
    required = maximal(c for gap,c in enumerate(baseline_cuts)
                       if not any(a < gap < b for a,b in windows))

    model = cp_model.CpModel()
    allocation = [[model.new_bool_var(f"x{v}_{t}") for t in range(1,args.tier+1)]
                  for v in range(n)]
    for value in allocation:
        model.add_exactly_one(value)
    cost = sum(read * t * allocation[v][t-1] for v,read in enumerate(reads)
               for t in range(1,args.tier+1))
    model.add(cost <= args.cap)
    model.minimize(cost)
    for v,t in enumerate(tiers):
        if t <= args.tier:
            model.add_hint(allocation[v][t-1], 1)

    rng = random.Random(251)
    families = []
    optional = defaultdict(list)
    for a,b in windows:
        orders, stats = profiles(pg, life, tiers, a,b, args.width, args.band, rng,
                                 args.spine, regions=windows)
        anchor_order = baseline[a:b]
        orders = list(dict.fromkeys([anchor_order, *orders[:args.retain]]))
        selectors = [model.new_bool_var(f"w{a}_{i}") for i in range(len(orders))]
        model.add_exactly_one(selectors)
        model.add_hint(selectors[0],1)
        adjacency = defaultdict(list)
        for order,selector in zip(orders,selectors):
            full = baseline[:a] + order + baseline[b:]
            full_cuts = list(cuts(pg,full))
            assert full_cuts[a] == baseline_cuts[a] and full_cuts[b] == baseline_cuts[b]
            local = maximal(c for c in full_cuts[a+1:b]
                            if not any(subset(c, fixed) for fixed in required))
            for clique in local:
                adjacency[clique].append(selector)
        for clique, selectors_using in adjacency.items():
            if len(selectors_using) == len(selectors):
                required.append(clique)
            else:
                optional[clique].append(selectors_using)
        families.append((a,b,orders,selectors))
        print("window", a,b,"choices",len(orders),"stats",stats, flush=True)

    required = maximal(required)
    optional = {c: groups for c,groups in optional.items()
                if not any(subset(c, fixed) for fixed in required)}
    for clique, groups in [(c, None) for c in required] + list(optional.items()):
        values = list(ssa_ids(clique))
        for t in range(1,args.tier+1):
            cap = 2*t-1
            if len(values) <= cap:
                continue
            occupied = sum(allocation[v][t-1] for v in values)
            if groups is None:
                model.add(occupied <= cap)
            else:
                for triggers in groups:
                    model.add(occupied <= cap+(len(values)-cap)*(1-sum(triggers)))
    print("model",len(required),len(optional),flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 2
    solver.parameters.random_seed = 251
    solver.parameters.max_time_in_seconds = args.limit
    status = solver.solve(model)
    print("status", solver.status_name(status), "bound", solver.best_objective_bound,
          "branches", solver.num_branches,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    order = list(baseline)
    for a,b,orders,selectors in families:
        order[a:b] = next(ordering for ordering,select in zip(orders,selectors)
                          if solver.boolean_value(select))
    assert len(set(order)) == len(pg.ops)
    q = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[i] for i in order],pg.outputs))
    assigned = [next(t for t in range(1,args.tier+1) if solver.boolean_value(allocation[v][t-1]))
                for v in list(range(32))+[pg.ops[i].dest for i in order]]
    n,b,e,r,*_ = ea.extract_liveness_and_cliques(q)
    proposal = ea.emit_ir_from_ssa(q,ea.color_tiers_fast(n,b,e,r,assigned))
    found = ea.verify_and_score_ir(proposal)
    assert found == solver.value(cost)
    print("score",found, "span",sum(last-first for first,last in zip(b,e)),flush=True)
    (WORK/f"{args.label}_best.ir").write_text(proposal)
    (WORK/f"{args.label}_order.txt").write_text(repr(order)+"\n")


if __name__ == "__main__":
    main()

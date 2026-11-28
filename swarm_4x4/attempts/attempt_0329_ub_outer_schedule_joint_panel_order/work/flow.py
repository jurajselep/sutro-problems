"""Joint scheduling by fungible per-output, per-tier inventories.

An addition may consume any two disjoint live forest components of its output
in the selected tiers. Every component starts at a product, and consumption
removes it before producing the union, so no explicit tree enumeration is needed.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import time

from ortools.sat.python import cp_model

from pilot import WORK, ea


def solve(args):
    raw = args.anchor.read_text()
    pg, address = ea.parse_ir_to_ssa(raw)
    semantics = ea.decompile_semantics(pg)
    panel = tuple(map(int, args.panel.split(",")))
    tiers = range(1, args.tiers + 1)
    selected = {v for v, (tag, c, _) in semantics.items() if tag == "C" and c in panel}
    fixed = []
    before = defaultdict(list)
    products = defaultdict(list)
    original = {}
    for op in pg.ops:
        c = semantics[op.dest][1]
        if op.dest in selected and op.code == "add":
            before[len(fixed)].append(op)
            original[op.dest] = (len(fixed), len(before[len(fixed)]) - 1)
        else:
            fixed.append(op)
            if op.dest in selected:
                products[c].append(len(fixed))
    movable = panel if not args.movable else tuple(map(int, args.movable.split(",")))
    band = {c: args.band if c in movable else 0 for c in panel}
    open_cuts = {
        c: {g for op in pg.ops if op.dest in selected and semantics[op.dest][1] == c
            and op.code == "add" for g in range(max(products[c][1], original[op.dest][0] - band[c]),
                                                min(len(fixed), original[op.dest][0] + band[c]) + 1)}
        for c in panel
    }
    orig_roles = {c: {g: [semantics[op.dest][2] == 15 for op in ops
                          if semantics[op.dest][1] == c] for g, ops in before.items()}
                  for c in panel}
    slot_count = {g: len(ops) for g, ops in before.items()}
    for origin, dest in args.shift:
        assert slot_count.get(origin, 0) > 0 and 0 < dest <= len(fixed)
        slot_count[origin] -= 1
        slot_count[dest] = slot_count.get(dest, 0) + 1
        for c in panel:
            if origin in open_cuts[c] and dest >= products[c][1]:
                open_cuts[c].add(dest)
    pair_values = ()
    if args.pair_at:
        pair_c, pair_cut, pair_slot, pair_mask = args.pair_at
        assert pair_cut == min(open_cuts[pair_c]) and pair_slot == 0 and pair_c != args.balance
        pair_values = tuple(v for v in selected
                            if semantics[v][:2] == ("C", pair_c)
                            and (m := semantics[v][2]).bit_count() == 1 and m & pair_mask)
        assert len(pair_values) == 2
    order = []
    for g in range(1, len(fixed) + 1):
        order.append((g, fixed[g - 1]))
        options = tuple(c for c in panel if g in open_cuts[c])
        if options:
            for s in range(max(slot_count.get(g, 0), args.slots)):
                order.append((g, (s, options)))
    positions = {op.dest: i for i, (_, op) in enumerate(order, 1) if isinstance(op, ea.SSAOp)}
    n, _, _, weight, _, _ = ea.extract_liveness_and_cliques(pg)
    latest = {v: 0 for v in range(n) if v not in selected}
    for _, op in [(g, op) for g, op in order if isinstance(op, ea.SSAOp)]:
        for v in op.srcs:
            latest[v] = positions[op.dest]
    for v in pg.outputs:
        if v not in selected:
            latest[v] = len(order) + 1

    model = cp_model.CpModel()
    cost = []
    used = []
    pressure = []
    capacities = {}
    tier = {}
    stock = {c: {kind: [0] * args.tiers for kind in ("leaf", "branch", "root")} for c in panel}
    moves = defaultdict(list)
    forced_pair = {}
    merges = defaultdict(list)
    roots = defaultdict(list)
    first = defaultdict(list)
    second = defaultdict(list)

    def amounts(label, size, maximum):
        return [model.new_int_var(0, maximum, f"{label}_{t}") for t in range(size)]

    def indicator(label):
        return amounts(label, args.tiers, 1)

    def charge(vec, times):
        cost.extend(times * t * x for t, x in zip(tiers, vec))

    def assign(v):
        x = indicator(f"v{v}")
        model.add(sum(x) == 1)
        charge(x, weight[v])
        for t, val in zip(tiers, x):
            model.add_hint(val, int(ea.addr_cost(address[v]) == t))
        tier[v] = x
        return x

    for v in range(n):
        if v not in selected or v in positions:
            assign(v)

    def check_cut(i):
        for at, t in enumerate(tiers):
            x = tuple(stock[c][kind][at] for c in panel for kind in ("leaf", "branch", "root")
                      if not isinstance(stock[c][kind][at], int))
            y = tuple(tier[v][at] for v, end in latest.items() if positions.get(v, 0) <= i < end)
            ids = tuple(sorted(var.index for var in (*x, *y)))
            if ids and ids not in capacities:
                capacities[ids] = model.add(sum(x) + sum(y) <= 2 * t - 1)

    check_cut(0)
    for i, (g, op) in enumerate(order, 1):
        if isinstance(op, ea.SSAOp):
            if op.dest in selected:
                c = semantics[op.dest][1]
                for at, x in enumerate(tier[op.dest]):
                    previous = stock[c]["leaf"][at]
                    if isinstance(previous, int):
                        stock[c]["leaf"][at] = x
                    else:
                        value = model.new_int_var(0, min(4, 2 * (at + 1) - 1), f"arr_{i}_{at}")
                        model.add(value == previous + x)
                        stock[c]["leaf"][at] = value
            pressure.extend(stock[c][kind][at] for c in panel for kind in ("leaf", "branch")
                            for at in range(args.tiers))
        else:
            slot, options = op
            hint = before[g][slot] if slot < len(before[g]) else None
            activation = []
            for c in options:
                is_last = g >= products[c][-1]
                kinds = []
                if not args.pinned or False in orig_roles[c].get(g, []):
                    kinds.append(False)
                if is_last and (not args.pinned or True in orig_roles[c].get(g, [])):
                    kinds.append(True)
                for root in kinds:
                    active = model.new_bool_var(f"active_{i}_{c}_{root}")
                    take = amounts(f"take_{i}_{c}_{root}", args.tiers, 2)
                    give = indicator(f"give_{i}_{c}_{root}")
                    source = "branch" if root and c == args.balance else "leaf"
                    target = "root" if root else "branch" if c == args.balance else "leaf"
                    model.add(sum(take) == 2 * active)
                    model.add(sum(give) == active)
                    if pair_values and (c, g, slot, root) == (pair_c, pair_cut, pair_slot, False):
                        model.add(active == 1)
                        for k, x in enumerate(take):
                            model.add(x == sum(tier[v][k] for v in pair_values))
                        forced_pair[i] = pair_values
                    activation.append(active)
                    charge(give, 1)
                    record = (c, root, active, take, give, source, target)
                    moves[i].append(record)
                    if args.tight:
                        if root:
                            model.add(sum(roots[c]) + active <= sum(second[c]) -
                                      sum(var for event, var in second[c, "events"] if event == i))
                        else:
                            f = model.new_bool_var(f"first_{i}_{c}")
                            first[c].append(f)
                            if g < products[c][3 if c == args.balance else 2]:
                                model.add(f == active)
                            else:
                                s = model.new_bool_var(f"second_{i}_{c}")
                                model.add(f + s == active)
                                model.add(sum(second[c]) + s <= sum(first[c][:-1]))
                                second[c].append(s)
                                second[c, "events"].append((i, s))
                    (roots if root else merges)[c].append(active)
                    compatible = (hint is not None and semantics[hint.dest][:2] == ("C", c)
                                  and (semantics[hint.dest][2] == 15) == root)
                    reads = [ea.addr_cost(address[v]) for v in hint.srcs] if compatible else []
                    model.add_hint(active, int(compatible))
                    for t, u, v in zip(tiers, take, give):
                        model.add_hint(u, reads.count(t))
                        model.add_hint(v, int(compatible and ea.addr_cost(address[hint.dest]) == t))
            model.add_at_most_one(activation)
            if slot and activation and used:
                model.add(sum(activation) <= sum(used[-1]))
            used.append(activation)
            for c in options:
                choices = [r for r in moves[i] if r[0] == c]
                for kind in stock[c]:
                    taking = [x[3] for x in choices if x[5] == kind]
                    giving = [x[4] for x in choices if x[6] == kind]
                    if not taking and not giving:
                        continue
                    for k, t in enumerate(tiers):
                        current = stock[c][kind][k]
                        removed = sum(x[k] for x in taking)
                        added = sum(x[k] for x in giving)
                        limit = min(4, 2*t-1) if kind != "root" else 1
                        after = model.new_int_var(0, limit, f"stock_{i}_{c}_{kind}_{t}")
                        if taking:
                            model.add(removed <= current)
                        model.add(after == current + added - removed)
                        stock[c][kind][k] = after
        check_cut(i)
    assert not pair_values or len(forced_pair) == 1
    for c in panel:
        model.add_exactly_one(roots[c])
        model.add(sum(merges[c]) == 2)
        if args.tight:
            model.add_exactly_one(first[c])
            model.add_exactly_one(second[c])
        for kind in ("leaf", "branch"):
            model.add(sum(stock[c][kind]) == 0)
    model.add(sum(cost) <= args.target)
    if args.pressure:
        model.minimize(sum(pressure))
    if args.min_cost:
        model.minimize(sum(cost))
    print("model", args.panel, args.balance, args.shift, len(order), len(capacities),
          len(model.proto.variables), flush=True)

    start = time.monotonic()
    if args.highs or args.relax:
        from linear import solve_linear
        value, status, objective = solve_linear(model, args.seconds, args.relax)
        if value is None:
            return status, objective
    else:
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = args.seconds
        solver.parameters.num_workers = args.workers
        solver.parameters.random_seed = 329
        solver.parameters.symmetry_level = 0
        result = solver.solve(model)
        print("result", solver.status_name(result), "seconds", time.monotonic()-start,
              "branches", solver.num_branches, "conflicts", solver.num_conflicts, flush=True)
        if result not in (cp_model.FEASIBLE, cp_model.OPTIMAL):
            return
        value = solver.value
    chosen = {v: next(t for t, x in zip(tiers, xs) if value(x)) for v, xs in tier.items()}
    tokens = defaultdict(list)
    schedule = []
    for i, (_, op) in enumerate(order, 1):
        if isinstance(op, ea.SSAOp):
            schedule.append(op)
            if op.dest in selected:
                c = semantics[op.dest][1]
                tokens[c, "leaf", chosen[op.dest]].append(op.dest)
            continue
        for c, root, active, take, give, src, dst in moves[i]:
            if not value(active):
                continue
            if i in forced_pair:
                reads = forced_pair[i]
                for v in reads:
                    tokens[c, src, chosen[v]].remove(v)
            else:
                reads = tuple(tokens[c, src, t].pop() for t, x in zip(tiers, take)
                              for _ in range(value(x)))
            t = next(t for t, x in zip(tiers, give) if value(x))
            dest = pg.outputs[c] if root else n + i
            chosen[dest] = t
            tokens[c, dst, t].append(dest)
            schedule.append(ea.SSAOp("add", dest, reads))
    final = ea.canonicalize_ssa(ea.SSAProgram(schedule, pg.outputs))
    by_id = [chosen[v] for v in range(32)] + [chosen[op.dest] for op in schedule]
    n, born, end, weight, _, _ = ea.extract_liveness_and_cliques(final)
    alloc = ea.color_tiers_fast(n, born, end, weight, by_id)
    ir = ea.emit_ir_from_ssa(final, alloc)
    actual = ea.verify_and_score_ir(ir)
    assert actual == sum(t * w for t, w in zip(by_id, weight))
    out, score, exact = ea.solve_tier_exact(final, max_tier=8, cutoff=actual+1, time_limit=3)
    if out:
        ir = ea.emit_ir_from_ssa(final, out)
        assert ea.verify_and_score_ir(ir) == score
    else:
        score = actual
    args.output.write_text(ir)
    print("witness", actual, score, exact, "pressure", sum(x if isinstance(x, int) else value(x) for x in pressure), flush=True)
    return "witness", score


def parser():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor", type=Path, default=WORK/"control.ir")
    ap.add_argument("--output", type=Path, default=WORK/"flow.ir")
    ap.add_argument("--panel", default="0,4,8,12,13")
    ap.add_argument("--balance", type=int, default=-1)
    ap.add_argument("--band", type=int, default=0)
    ap.add_argument("--slots", type=int, default=0)
    ap.add_argument("--target", type=int, default=665)
    ap.add_argument("--tiers", type=int, default=8)
    ap.add_argument("--seconds", type=float, default=20)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--pressure", action="store_true")
    ap.add_argument("--pinned", action="store_true")
    ap.add_argument("--highs", action="store_true")
    ap.add_argument("--relax", action="store_true")
    ap.add_argument("--shift", nargs=2, action="append", type=int, default=[])
    ap.add_argument("--min-cost", action="store_true")
    ap.add_argument("--tight", action="store_true")
    ap.add_argument("--movable")
    ap.add_argument("--pair-at", nargs=4, type=int, metavar=("OUTPUT","CUT","SLOT","MASK"))
    return ap


if __name__ == "__main__":
    solve(parser().parse_args())

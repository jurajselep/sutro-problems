"""Exact endpoint selection on a fixed linear skeleton, with optional re-entry debits."""
from collections import defaultdict
from itertools import combinations
import argparse
import json
from pathlib import Path

from ortools.sat.python import cp_model

from reentry import ANCHORS, ROOT, TIERS, charges, episodes, replay

COORD = {pair: i for i, pair in enumerate(combinations(range(32), 2))}


def wedge(u, v):
    result = 0
    while u:
        i = (u & -u).bit_length() - 1
        u &= u - 1
        w = v
        while w:
            j = (w & -w).bit_length() - 1
            w &= w - 1
            if i < 32 and j < 32 and i != j:
                result ^= 1 << COORD[tuple(sorted((i, j)))]
    return result


def support(mask):
    while mask:
        index = (mask & -mask).bit_length() - 1
        yield index
        mask &= mask - 1


def build(data, limits, labels, free_labels=False, multiset=False, extra=0, minimize=None, endpoint_limits=True):
    row = data["row"]
    clean = {1 << (a - 1) for a in data["clean"]}
    states = replay(data["ops"])
    history = {t: episodes(states, t)[0] for t in TIERS}
    options = {}
    for stage, mem in enumerate(states):
        fastest = {v: a for a, v in sorted(mem.items(), reverse=True)}
        for u, v in combinations(sorted(fastest), 2):
            a, b = fastest[u], fastest[v]
            debits = tuple((t, w, history[t][stage][w])
                           for t in TIERS for w in (u, v) if w in history[t][stage])
            if any(limits.get(t) == 0 for t, _, _ in debits):
                continue
            # A placement with the same endpoint, tier use and loss history is
            # interchangeable in this relaxation, which omits product destinations.
            sig = ((a > 4, b > 4), (a > 9, b > 9), debits)
            options.setdefault((u, v, sig), (stage, a, b))

    model = cp_model.CpModel()
    cap = row[7] if multiset else 1
    by_edge, by_dir, pay = (defaultdict(list) for _ in range(3))
    read_counts = {t: [] for t in TIERS}
    for (u, v, sig), placement in options.items():
        x = model.new_int_var(0, cap, f"place{len(model.proto.variables)}")
        by_edge[u, v].append((x, placement))
        for t, w, loss in sig[2]:
            pay[t, w, loss].append(x)
        for t, ports in zip(TIERS, sig[:2], strict=True):
            if count := sum(ports):
                read_counts[t].append(count * x)

    edge_vars = {}
    coords = defaultdict(list)
    for (u, v), placements in by_edge.items():
        x = model.new_int_var(0, cap, f"edge{u}_{v}")
        model.add(sum(p for p, _ in placements) == x)
        edge_vars[u, v] = x
        for w in (u, v):
            by_dir[w].append(x)
        for i in support(wedge(u, v)):
            coords[i].append(x)

    if endpoint_limits:
        active = []
        for w, occurrences in by_dir.items():
            x = model.new_bool_var(f"active{w}")
            active.append(x)
            degree = sum(occurrences)
            if w in clean:
                model.add(degree >= 4)
                model.add(x == 1)
            else:
                model.add(degree <= 3 * x)
            model.add(degree >= x)
        model.add(sum(active) == data["distinct"])
    model.add(sum(edge_vars.values()) == row[7])
    for t, bound in ((4, row[4]), (9, row[10] + row[0] - 31)):
        if t != minimize:
            model.add(sum(read_counts[t]) <= bound + extra)
        if (limit := limits.get(t)) is not None:
            selected = []
            for key, uses in pay.items():
                if key[0] == t:
                    x = model.new_bool_var(f"debit{key}")
                    model.add(sum(uses) >= 1).only_enforce_if(x)
                    model.add(sum(uses) == 0).only_enforce_if(~x)
                    selected.append(x)
            model.add(sum(selected) <= limit)

    # This independent diagnostic constrains all 64 required matrix-coordinate
    # pairs simultaneously, using the same selected exact products.
    if free_labels:
        for i in range(32):
            model.add(sum(x for (u, v), x in edge_vars.items()
                          if (u | v) & (1 << i)) >= 4)
        classes = [model.new_int_var(0, 7, f"class{i}") for i in range(32)]
        model.add(classes[0] == 0)
        for k in range(8):
            members = []
            for i, c in enumerate(classes):
                x = model.new_bool_var(f"class{k}member{i}")
                model.add(c == k).only_enforce_if(x)
                model.add(c != k).only_enforce_if(~x)
                members.append(x)
            model.add(sum(members) == 4)
        for (i, j), n in COORD.items():
            # Class 0 pairs with class 1, etc. Adjacent classes across blocks
            # have opposite orientation and must remain distinguishable.
            required = model.new_bool_var(f"cross{i}_{j}")
            model.add_allowed_assignments([classes[i], classes[j], required],
                [(a, b, int(a ^ b == 1)) for a in range(8) for b in range(8)])
            model.add(sum(coords[n]) >= 1).only_enforce_if(required)
    elif labels is not None:
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    n = COORD[tuple(sorted((labels[4*i+k], labels[16+4*k+j])))]
                    model.add(sum(coords[n]) >= 1)
    if minimize is not None:
        model.minimize(sum(read_counts[minimize]))
    return model, by_edge


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=float, default=8)
    parser.add_argument("--free-labels", action="store_true")
    parser.add_argument("--no-labels", action="store_true")
    parser.add_argument("--multiset", action="store_true")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--minimize", type=int, choices=TIERS)
    parser.add_argument("--no-endpoint-limits", action="store_true")
    parser.add_argument("--unrestricted", action="store_true")
    parser.add_argument("--rows", nargs="+", type=int, default=[168, 171, 175, 176])
    args = parser.parse_args()
    previous = next(ROOT.glob("attempts/attempt_0273_*/work/quotient_relabels.json"))
    saved = json.loads(previous.read_text())
    for idx in args.rows:
        name = f"anchor-{idx}"
        data = json.loads((ANCHORS / f"{name}.json").read_text())
        labels = None if args.no_labels else saved[name]["labels"]
        budgets = ({},) if args.unrestricted else ({4: 0, 9: 0}, {4: 1, 9: 0}, {4: 3, 9: 3}, {})
        for limits in budgets:
            model, by_edge = build(data, limits, labels, args.free_labels, args.multiset,
                                   args.extra, args.minimize, not args.no_endpoint_limits)
            solver = cp_model.CpSolver()
            solver.parameters.random_seed = 285
            solver.parameters.max_time_in_seconds = args.limit
            solver.parameters.num_workers = 1
            status = solver.solve(model)
            report = [name, limits, solver.status_name(status), solver.num_branches]
            if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                chosen = sorted(pos for placements in by_edge.values()
                                for var, pos in placements for _ in range(solver.value(var)))
                actual = [len(charges(replay(data["ops"]), chosen, t)) for t in TIERS]
                assert all(count <= limits.get(t, count) for t, count in zip(TIERS, actual))
                report.append(actual)
                if args.minimize:
                    report.append([solver.objective_value, solver.best_objective_bound])
                tag = f"m{int(args.multiset)}-e{args.extra}-o{args.minimize}-n{int(args.no_endpoint_limits)}-" + "-".join(str(limits.get(t, "any")) for t in TIERS)
                mode = "free" if args.free_labels else "bare" if args.no_labels else "fixed"
                path = Path(__file__).with_name(f"{name}-{mode}-{tag}.json")
                path.write_text(json.dumps({**data, "products": chosen, "episodes": actual}) + "\n")
            print(*report, flush=True)


if __name__ == "__main__":
    main()

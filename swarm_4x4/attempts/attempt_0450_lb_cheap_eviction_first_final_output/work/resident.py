"""Finite rank/residency relaxation for an ordered tier skeleton."""
from collections import Counter, defaultdict
import json
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
WEIGHTS = ("n0", "n1", "n4", "m4", "q4", "q1", "d")


def tier(address):
    return isqrt(address - 1) + 1


def load_ir(path):
    lines = path.read_text().splitlines()
    events = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *sources = map(int, args.split(","))
        if op != "copy" and len(sources) == 1:
            sources.insert(0, dst)
        events.append((op, dst, sources))
    return {"events": events, "exits": list(map(int, lines[-1].split(","))),
            "inputs": list(map(int, lines[0].split(",")))}


def solve(record, seconds=6, use_counts=True, *, maximize_finals=False,
          capacity_through=None):
    events = record["events"]
    size = len(events)
    finish = size + 1
    model = cp_model.CpModel()
    prior = defaultdict(list)
    intervals = defaultdict(list)
    finals = defaultdict(list)
    counts = defaultdict(list)
    products = []
    upper, rank, end, seal = [], [], [], []
    for pc, (op, dest, srcs, *_) in enumerate(events):
        dest_band = tier(dest)
        ports, domains, positive = [], [], []
        for port, address in enumerate(srcs):
            band = tier(address)
            # Every nonempty port chooses one existing version of the same tier.
            # A zero port may sample an anonymous zero cell.
            candidates = prior[band]
            domain = max((upper[j] for j in candidates), default=0)
            value = model.new_int_var(0, domain, f"read_{pc}_{port}")
            live = model.new_bool_var(f"positive_{pc}_{port}")
            model.add(value >= 1).only_enforce_if(live)
            model.add(value == 0).only_enforce_if(~live)
            choices = []
            for j in candidates:
                use = model.new_bool_var(f"use_{pc}_{port}_{j}")
                choices.append(use)
                model.add(value == rank[j]).only_enforce_if(use)
                model.add(end[j] >= pc + 1).only_enforce_if(use)
            model.add(sum(choices) == live)
            # All permanent cells are nonzero. A zero read needs at least one
            # unlocked address, whether or not its actual version was forgotten.
            model.add(sum(finals[band]) <= 2 * band - 2).only_enforce_if(~live)
            ports.append(value)
            domains.append(domain)
            positive.append((band, live, value))
        bound = (1 if op == "mul" else min(4, sum(domains)))
        upper.append(bound)
        weight = model.new_int_var(0, bound, f"rank_{pc}")
        actual_q = model.new_bool_var(f"quad_{pc}")
        model.add(weight >= 1).only_enforce_if(actual_q)
        model.add(weight == 0).only_enforce_if(~actual_q)
        rank.append(weight)
        if op == "mul":
            products.append(actual_q)
        elif op == "copy":
            model.add(weight == ports[0])
        else:
            model.add(weight <= sum(ports))
        for band, live, _ in positive:
            for threshold, key in ((1, "q1"), (2, "q4")):
                if band > threshold:
                    counts[key].append(live)
            if op == "mul" and band > 2:
                counts["m4"].append(~live)
            if op != "mul":
                for threshold, key in ((0, "n0"), (1, "n1"), (2, "n4")):
                    if band > threshold:
                        counts[key].append(~live)
            if band > 1:
                drop = model.new_bool_var(f"drop_{pc}_{len(counts['d'])}")
                model.add_min_equality(drop, [live, ~actual_q])
                counts["d"].append(drop)
        # Births at pc+1, reads at pc, simultaneous old-destination eviction
        # between the read and birth. Even a dead definition occupies its birth.
        stop = model.new_int_var(pc + 2, finish + 1, f"end_{pc}")
        span = model.new_int_var(1, finish - pc, f"span_{pc}")
        intervals[dest_band].append(model.new_interval_var(pc + 1, span, stop, f"life_{pc}"))
        end.append(stop)
        permanent = model.new_bool_var(f"final_{pc}") if bound >= 4 else model.new_constant(0)
        if bound >= 4:
            model.add(weight == 4).only_enforce_if(permanent)
            model.add(stop == finish + 1).only_enforce_if(permanent)
            finals[dest_band].append(permanent)
        seal.append(permanent)
        if bound:
            prior[dest_band].append(pc)
        # In the one-cell tier this write kills all earlier definitions there.
        if dest_band == 1:
            prior[dest_band] = [pc] if bound else []

    for band, lives in intervals.items():
        if capacity_through is None or band <= capacity_through:
            model.add_cumulative(lives, [1] * len(lives), 2 * band - 1)
    exit_layout = Counter(map(tier, record["exits"]))
    if maximize_finals:
        for band, fs in finals.items():
            model.add(sum(fs) <= exit_layout[band])
        model.maximize(sum(sum(fs) for fs in finals.values()))
    else:
        # Preserve exit cost and cumulative exit counts at every row cutoff.
        model.add(sum(sum(fs) for fs in finals.values()) == len(record["exits"]))
        model.add(sum(k * sum(fs) for k, fs in finals.items()) ==
                  sum(k * n for k, n in exit_layout.items()))
        for threshold in (2, 3, 4, 5):
            model.add(sum(sum(fs) for k, fs in finals.items() if k > threshold) ==
                      sum(n for k, n in exit_layout.items() if k > threshold))
    if use_counts and "row" in record:
        row = dict(zip(("c", "n0", "n1", "n4", "m4", "q4", "t0", "p", "q1",
                        "e4", "r9", "r16", "r25", "d"), record["row"]))
        for key in WEIGHTS:
            model.add(sum(counts[key]) == row[key])
        # Each essential product has nonzero alternating image; extra
        # nonessential nonzero products may also occur.
        model.add(sum(products) >= row["p"])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 2
    solver.parameters.random_seed = 450
    solver.parameters.max_time_in_seconds = seconds
    status = solver.solve(model)
    result = dict(status=solver.status_name(status))
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        occupied = []
        for pc, (_, dst, *_) in enumerate(events):
            if solver.value(seal[pc]):
                occupied.append((pc, tier(dst)))
        result["final_versions"] = occupied
        result["ranks"] = [solver.value(v) for v in rank]
        if maximize_finals:
            result["maximum_bound"] = int(solver.best_objective_bound)
    return result


def main():
    source, = HERE.parent.parent.glob("attempt_0323_*/work/traces448.json")
    records = json.loads(source.read_text())["paths"]
    outcomes = []
    control = solve(load_ir(HERE.parent / "candidate/best_4x4.ir"), seconds=12)
    print("665 positive control:", control["status"], flush=True)
    for i, row in enumerate(records):
        weak = solve(row, use_counts=False)
        typed = solve(row)
        outcomes.append({"row": row["row"], "untyped": weak, "typed": typed})
        print(i, weak["status"], typed["status"], flush=True)
    print(Counter((r["untyped"]["status"], r["typed"]["status"]) for r in outcomes))
    (HERE / "results.json").write_text(json.dumps({"control": control, "rows": outcomes}, indent=2) + "\n")


if __name__ == "__main__":
    main()

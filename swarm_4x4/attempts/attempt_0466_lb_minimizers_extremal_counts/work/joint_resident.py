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
          capacity_through=None, joined=False, initial_live=False,
          free_input_tiers=False, window_budget=True, final_linear=True):
    events = record["events"]
    size = len(events)
    finish = size + 1
    model = cp_model.CpModel()
    prior = defaultdict(list)
    intervals = defaultdict(list)
    finals = defaultdict(list)
    counts = defaultdict(list)
    products = []
    linear, port_linear, writes, imports, nonzero_products = [], [], [], [], []
    upper, rank, end, seal = [], [], [], []
    input_stops, input_uses, nonmul_input_uses = {}, defaultdict(list), defaultdict(list)
    initial_by_tier = defaultdict(list)
    initial_addresses = record["inputs"]
    if free_input_tiers:
        read_tiers = sorted({tier(a) for _, _, srcs, *_ in events for a in srcs})
        initial_addresses = [a for t in read_tiers for a in range((t-1)**2 + 1, t**2 + 1)]
    present = {}
    if initial_live:
        for address in initial_addresses:
            band = tier(address)
            initial_by_tier[band].append(address)
            stop = model.new_int_var(1, finish + 1, f"initial_end_{address}")
            input_stops[address] = stop
            if free_input_tiers:
                live_at_entry = model.new_bool_var(f"initial_present_{address}")
                present[address] = live_at_entry
                interval = model.new_optional_interval_var(0, stop, stop, live_at_entry, f"initial_{address}")
                band_inputs = initial_by_tier[band]
                if len(band_inputs) > 1:
                    model.add_implication(live_at_entry, present[band_inputs[-2]])
            else:
                present[address] = model.new_constant(1)
                interval = model.new_interval_var(0, stop, stop, f"initial_{address}")
            intervals[band].append(interval)
        model.add(sum(present.values()) == len(record["inputs"]))
    for pc, (op, dest, srcs, *_) in enumerate(events):
        dest_band = tier(dest)
        ports, domains, positive, source_linear = [], [], [], []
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
            lin = model.new_bool_var(f"linear_{pc}_{port}") if joined else None
            source_linear.append(lin)
            choices = []
            for j in candidates:
                use = model.new_bool_var(f"use_{pc}_{port}_{j}")
                choices.append(use)
                model.add(value == rank[j]).only_enforce_if(use)
                model.add(end[j] >= pc + 1).only_enforce_if(use)
                if joined:
                    model.add(lin == linear[j]).only_enforce_if(use)
            if initial_live:
                for initial in initial_by_tier[band]:
                    use = model.new_bool_var(f"initial_use_{pc}_{port}_{initial}")
                    choices.append(use)
                    input_uses[initial].append(use)
                    if op != "mul":
                        nonmul_input_uses[initial].append(use)
                    model.add(value == 0).only_enforce_if(use)
                    model.add(input_stops[initial] >= pc + 1).only_enforce_if(use)
                    if joined:
                        model.add(lin == 1).only_enforce_if(use)
                model.add_exactly_one(choices)
            else:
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
        if joined:
            result_lin = model.new_bool_var(f"linear_written_{pc}")
            linear.append(result_lin)
            port_linear.append(source_linear)
            writes.append(dest_band)
            imports.append(sum(tier(a) > 2 for a in srcs) if op != "mul" and dest_band <= 2 else 0)
            if op == "mul":
                model.add(result_lin == 0)
                for lin in source_linear:
                    model.add(lin == 1).only_enforce_if(actual_q)
                cheap_ports = sum(tier(a) <= 2 for a in srcs)
                nonzero_products.append((pc, cheap_ports, actual_q))
            elif op == "copy":
                model.add(result_lin == source_linear[0])
            else:
                x, y = source_linear
                model.add(result_lin <= x + y)
                model.add(result_lin >= x - y)
                model.add(result_lin >= y - x)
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
            if joined and final_linear:
                model.add(linear[pc] == 0).only_enforce_if(permanent)
            model.add(stop == finish + 1).only_enforce_if(permanent)
            finals[dest_band].append(permanent)
        seal.append(permanent)
        if "fixed_finals" in record:
            model.add(permanent == int(pc in record["fixed_finals"]))
        if bound or initial_live:
            prior[dest_band].append(pc)
        # In the one-cell tier this write kills all earlier definitions there.
        if dest_band == 1:
            prior[dest_band] = [pc] if bound or initial_live else []

    if initial_live:
        untouched = []
        for address in initial_addresses:
            if input_uses[address]:
                model.add_max_equality(present[address], input_uses[address])
            else:
                model.add(present[address] == 0)
            read_nonmul = model.new_bool_var(f"initial_nonmul_{address}")
            if nonmul_input_uses[address]:
                model.add_max_equality(read_nonmul, nonmul_input_uses[address])
            else:
                model.add(read_nonmul == 0)
            untouched.append(present[address] - read_nonmul)
        if use_counts and "row" in record:
            model.add(sum(untouched) == record["row"][0])
    if joined and window_budget:
        # Rank of the cheap demands within a window is bounded by the
        # cells with linear capacity at entry plus all actual slow imports.
        # A nonzero alternating product on two cheap ports needs rank two.
        from itertools import pairwise
        cut_sets = [list(range(offset, size, 8)) for offset in (0, 4)]
        for cuts in cut_sets:
            cuts = sorted({0, *cuts, size})
            dimensions = []
            for lo, hi in pairwise(cuts):
                inside = [(pc, n, q) for pc, n, q in nonzero_products if lo <= pc < hi]
                if not inside:
                    continue
                dimension = model.new_int_var(0, sum(n for _, n, _ in inside), f"window_{lo}_{hi}")
                dimensions.append(dimension)
                occupied = sum(seal[j] for j in range(lo) if writes[j] <= 2)
                mul_reserved = int(lo > 0 and events[lo-1][0] == "mul" and writes[lo-1] <= 2)
                model.add(dimension <= 4 - occupied - mul_reserved + sum(imports[lo:hi]))
                for _, n, active in inside:
                    model.add(dimension >= n).only_enforce_if(active)
            # Each of the 32 input coordinates lies in the span of all
            # product operands. Each above-four product port supplies one.
            model.add(sum(dimensions) + sum(2 - n for _, n, _ in nonzero_products) >= 32)
        for pc, n, active in nonzero_products:
            if n:
                # Singleton window: no import at its multiply instruction.
                occupied = sum(seal[j] for j in range(pc) if writes[j] <= 2)
                mul_reserved = int(pc > 0 and events[pc-1][0] == "mul" and writes[pc-1] <= 2)
                model.add(occupied + mul_reserved + n <= 4).only_enforce_if(active)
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
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 466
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


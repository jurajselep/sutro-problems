"""Couple exact backward selector parity to the port choices and suffix-pair budget."""
from collections import Counter
from itertools import permutations, product
import json
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model

ATTEMPTS = Path(__file__).resolve().parents[2]


def peer(number, path):
    return next(ATTEMPTS.glob(f"attempt_{number:04d}_*")) / path


def tier(address):
    return isqrt(address - 1) + 1


def backward_demands(events, exits):
    demand = {a: 1 << i for i, a in enumerate(exits)}
    writes = []
    for op, dst, src, *_ in reversed(events):
        mask = demand.pop(dst, 0)
        writes.append(mask)
        if op != "mul":
            for addr in src:
                demand[addr] = demand.get(addr, 0) ^ mask
    return writes[::-1]


def rank_rows(op):
    if op == "mul":
        return [(a, b, r) for a, b, r in product(range(5), range(5), range(2))]
    return [(a, b, r) for a, b, r in product(range(5), repeat=3)
            if abs(a-b) <= r <= min(4, a+b)]


def probe(record, use_cut, use_tags, enforce_outputs=False):
    events, exits = record["events"], record["exits"]
    reads = [a for _, _, src, *_ in events for a in src] + exits
    paid = sum(a > 25 for a in reads)
    model = cp_model.CpModel()
    live = dict.fromkeys(record["inputs"], 0)
    edited = []
    # Each candidate source is a physical pre-write version. This version
    # indexing is shared exactly by the rank model and the tag equations.
    live_version = dict.fromkeys(record["inputs"], None)
    consumers = [[] for _ in events]
    pure_ports = []
    active_cuts = []
    products = 0
    cut_losses = {k: [] for k in (16, 25)}
    selected_tiers = {tier(a): [] for a in reads}
    raw_tiers = Counter(map(tier, (a for _, _, src, *_ in events for a in src)))
    input_uses = {a: [] for a in record["inputs"]}
    for i, (op, dst, srcs, *_) in enumerate(events):
        products += op == "mul"
        ranks, pure, changes, read_high = [], [], [], {k: [] for k in cut_losses}
        for j, source in enumerate(srcs):
            alternatives = [a for a in live if tier(a) in raw_tiers and abs(tier(a) - tier(source)) <= 1]
            assert source in alternatives
            choices = [model.new_bool_var(f"source_{i}_{j}_{a}") for a in alternatives]
            model.add_exactly_one(choices)
            if enforce_outputs:
                model.add(choices[alternatives.index(source)] == 1)
            for k in read_high:
                high = model.new_bool_var(f"above_{k}_{i}_{j}")
                model.add(high == sum(choice for a, choice in zip(alternatives, choices) if a > k))
                read_high[k].append(high)
            rank = model.new_int_var(0, 4, f"rank_{i}_{j}")
            for a, choice in zip(alternatives, choices, strict=True):
                model.add(rank == live[a]).only_enforce_if(choice)
                selected_tiers[tier(a)].append(choice)
                if live_version[a] is None:
                    input_uses[a].append(choice)
                if op != "mul" and live_version[a] is not None:
                    consumers[live_version[a]].append((i, choice))
            ranks.append(rank)
            changes.append(~choices[alternatives.index(source)])
            is_pure = model.new_bool_var(f"pure_{i}_{j}")
            model.add(rank == 0).only_enforce_if(is_pure)
            model.add(rank > 0).only_enforce_if(~is_pure)
            pure.append(is_pure)
        pure_ports.append(pure)
        changed = model.new_bool_var(f"changed_{i}")
        model.add_max_equality(changed, changes)
        edited.append(changed)
        result = model.new_int_var(0, 4, f"result_{i}")
        if op == "copy":
            model.add(result == ranks[0])
        else:
            model.add_allowed_assignments(ranks + [result], rank_rows(op))
        live[dst] = result
        live_version[dst] = i

        if use_cut:
            # A valid critical head reads at least one pure source, since its
            # removal drops the pure-read span. All high reads follow or meet it.
            cut = model.new_bool_var(f"cut_{i}")
            active_cuts.append(cut)
            if products < 4:
                model.add(cut == 0)
            model.add_bool_or(pure).only_enforce_if(cut)
            post = model.new_bool_var(f"post_{i}")
            model.add(post == sum(active_cuts))
            for k, high in read_high.items():
                for j, port in enumerate(high):
                    pre_paid = model.new_bool_var(f"pre_paid_{k}_{i}_{j}")
                    model.add_min_equality(pre_paid, [~post, port])
                    cut_losses[k].append(pre_paid)
                if op in ("add", "sub"):
                    pair = model.new_bool_var(f"pair_{k}_{i}")
                    model.add_min_equality(pair, [post, *high, *(~x for x in pure)])
                    cut_losses[k].append(pair)

    for k, choices in selected_tiers.items():
        model.add(sum(choices) == raw_tiers[k])
    for choices in input_uses.values():
        model.add_bool_or(choices)

    if enforce_outputs:
        for addr in exits:
            model.add(live[addr] == 4)

    if use_cut:
        assert paid >= 10
        for k, losses in cut_losses.items():
            model.add(sum(losses) <= sum(a > k for a in reads) + k - 35)
        model.add_exactly_one(active_cuts)
        suffix = []
        for i in reversed(range(len(events))):
            suffix.extend(pure_ports[i])
            model.add(sum(suffix) >= 32).only_enforce_if(active_cuts[i])

    if use_tags:
        writes = backward_demands(events, exits)
        tags = [w for w, (op, *_) in zip(writes, events) if op == "mul"]
        selectors = [(1 << k, 4) for k in range(16)]
        selectors += [(sum(1 << (4 * i + j) for i, j in enumerate(p)), 16)
                      for p in permutations(range(4))]
        for selector, floor in selectors:
            if sum((tag & selector).bit_count() % 2 for tag in tags) < floor:
                # An original even-demand write cannot be the last edited
                # instruction changing this selector's backward expansion.
                model.add_bool_or(edited[i] for i, (op, *_) in enumerate(events)
                                  if op != "mul" and (writes[i] & selector).bit_count() % 2)

        # Replay one deficient singleton and one deficient invertible
        # selector on the *edited* routing. These guards are independent of
        # how a chosen quadratic form was computed.
        deficient = [(selector, floor) for selector, floor in selectors
                     if sum((tag & selector).bit_count() % 2 for tag in tags) < floor]
        for floor in (4, 16):
            witness = next((selector for selector, f in deficient if f == floor), None)
            if witness is None:
                continue
            demands = [model.new_bool_var(f"demand_{floor}_{i}") for i in range(len(events))]
            exit_versions = {live_version[a] for j, a in enumerate(exits) if witness >> j & 1}
            for i, arcs in enumerate(consumers):
                parity = [~demands[i] if i not in exit_versions else demands[i]]
                for j, choice in arcs:
                    signal = model.new_bool_var(f"signal_{floor}_{i}_{j}")
                    model.add_min_equality(signal, [choice, demands[j]])
                    parity.append(signal)
                model.add_bool_xor(parity)
            model.add(sum(d for d, (op, *_) in zip(demands, events) if op == "mul") >= floor)

    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 4
    solver.parameters.random_seed = 417
    return solver.status_name(solver.solve(model))


def read_ir(path):
    lines = path.read_text().splitlines()
    events = []
    for line in lines[1:-1]:
        op, arguments = line.split()
        dst, *sources = map(int, arguments.split(","))
        if op != "copy" and len(sources) == 1:
            sources.insert(0, dst)
        events.append((op, dst, sources))
    return {"inputs": list(map(int, lines[0].split(","))),
            "events": events, "exits": list(map(int, lines[-1].split(",")))}


def main():
    for path in (Path(__file__).resolve().parents[1] / "candidate/best_4x4.ir",
                 peer(404, "work/allocation_paired.ir")):
        control = probe(read_ir(path), True, True, enforce_outputs=True)
        print(path.name, control, flush=True)
        assert control in ("OPTIMAL", "FEASIBLE")

    data = json.loads(peer(323, "work/traces448.json").read_text())["paths"]
    rows = [int(line.split()[0]) for line in peer(237, "work/frontier448.txt").read_text().splitlines()]
    summary = Counter()
    for row, trace in zip(rows, data, strict=True):
        if row not in (461, 463):
            continue
        outcomes = tuple(probe(trace, cut, tags) for cut, tags in
                         ((False, True), (True, True)))
        print(row, *outcomes, flush=True)
        summary[outcomes] += 1
    print(summary)


if __name__ == "__main__":
    main()

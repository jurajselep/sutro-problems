"""Join fixed physical-version residency and original-coordinate derivative ranks."""
from collections import Counter
from dataclasses import dataclass, field
import json
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
KEYS = ("c", "n0", "n1", "n4", "m4", "q4", "t0", "p", "q1", "e4",
        "r9", "r16", "r25", "d")


@dataclass
class Version:
    birth: int
    address: int
    linear: int
    quadratic: bool
    reads: list = field(default_factory=list)


def load_ir(path):
    lines = path.read_text().splitlines()
    inputs = list(map(int, lines[0].split(",")))
    exits = list(map(int, lines[-1].split(",")))
    events = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *src = map(int, args.split(","))
        if op != "copy" and len(src) == 1:
            src.insert(0, dst)
        events.append((op, dst, src))
    return dict(inputs=inputs, exits=exits, events=events)


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            pivot = v.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = v
                break
            v ^= pivots[pivot]
    return len(pivots)


def versions_and_ranks(trace):
    versions = [Version(0, a, 1 << i, False) for i, a in enumerate(trace["inputs"])]
    memory = {v.address: i for i, v in enumerate(versions)}
    products = []
    reads = []
    for t, (op, dst, addresses, *flags) in enumerate(trace["events"], 1):
        sources = [memory[a] for a in addresses]
        for i in sources:
            versions[i].reads.append(2 * t - 1)
            reads.append((i, op, flags[0] if flags else None))
        a = versions[sources[0]].linear
        if op == "copy":
            linear = a
        else:
            b = versions[sources[1]].linear
            if op == "mul":
                products.append((a, b))
                linear = 0
            else:
                assert op in ("add", "sub")
                linear = a ^ b
        memory[dst] = len(versions)
        versions.append(Version(2 * t, dst, linear, bool(flags and flags[0])))
    for addr in trace["exits"]:
        i = memory[addr]
        versions[i].reads.append(2 * len(trace["events"]) + 1)
        reads.append((i, "exit", None))
    ranks = []
    for u in range(len(trace["inputs"])):
        bit = 1 << u
        ranks.append(rank((b if a & bit else 0) ^ (a if b & bit else 0)
                          for a, b in products))
    return versions, reads, ranks


def solve(trace, mode, enforce_row=True):
    versions, reads, ranks = versions_and_ranks(trace)
    bands = [1 + isqrt(v.address - 1) for v in versions]
    tiers = max(7, max(bands))
    cost = sum(bands[i] for i, _, _ in reads)
    if "row" in trace:
        assert cost == 448
        row = dict(zip(KEYS, trace["row"], strict=True))
    else:
        row = {f"r{t*t}": sum(bands[i] > t for i, _, _ in reads) for t in (3, 4, 5)}

    model = cp_model.CpModel()
    assign = [[model.new_bool_var(f"v{i}_tier{t}") for t in range(1, tiers + 1)]
              for i in range(len(versions))]
    for options in assign:
        model.add_exactly_one(options)
    for tick in {v.birth for v in versions}:
        live = [i for i, v in enumerate(versions)
                if v.birth <= tick <= max(v.reads, default=v.birth)]
        for t in range(tiers):
            cap = 2 * t + 1
            model.add(sum(assign[i][t] for i in live) <= cap)
    weights = [len(v.reads) for v in versions]
    model.add(sum((t + 1) * weight * assign[i][t]
                  for i, weight in enumerate(weights) for t in range(tiers)) <= cost)

    def fix_read_count(key, tier, predicate):
        if key not in row:
            return
        selected = [i for i, op, result in reads if predicate(i, op, result)]
        assert sum(bands[i] > tier for i in selected) == row[key], key
        model.add(sum(assign[i][t] for i in selected for t in range(tier, tiers)) == row[key])

    if enforce_row:
        for tier in (3, 4, 5):
            fix_read_count(f"r{tier*tier}", tier, lambda *_: True)
        for key, tier in (("n0", 0), ("n1", 1), ("n4", 2)):
            fix_read_count(key, tier, lambda i, op, _: not versions[i].quadratic
                           and op not in ("mul", "exit"))
        fix_read_count("m4", 2, lambda i, op, _: not versions[i].quadratic and op == "mul")
        for key, tier in (("q1", 1), ("q4", 2)):
            fix_read_count(key, tier, lambda i, op, _: versions[i].quadratic and op != "exit")
        fix_read_count("d", 1, lambda i, op, result: versions[i].quadratic
                       and op != "exit" and not result)
        fix_read_count("e4", 2, lambda i, op, _: op == "exit")

    high_deficiencies = []
    for i, r in enumerate(ranks):
        if r < 4:
            if weights[i] == 1:
                high_deficiencies.extend(assign[i][5:])
            if mode == "high-one-touch" and weights[i] == 1:
                model.add(sum(assign[i][5:]) == 0)
            elif mode == "all-originals":
                model.add_bool_or([])

    if mode == "min-repairs":
        model.minimize(sum(high_deficiencies))

    # Hint the archived assignment; it also independently witnesses the baseline.
    for i, options in enumerate(assign):
        for t, option in enumerate(options, 1):
            model.add_hint(option, int(t == bands[i]))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 2
    status = solver.solve(model)
    objective = {}
    if mode == "min-repairs" and status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        objective = dict(repairs=solver.objective_value, lower=solver.best_objective_bound)
    return dict(cost=cost, status=solver.status_name(status), **objective,
                deficient=sum(r < 4 for r in ranks),
                one_touch_deficient=sum(r < 4 and weights[i] == 1 for i, r in enumerate(ranks)),
                fixed_high_deficient=sum(r < 4 and weights[i] == 1 and bands[i] > 5
                                         for i, r in enumerate(ranks)))


def main():
    archive = next((SWARM / "attempts").glob("attempt_0323_*/work/traces448.json"))
    records = json.loads(archive.read_text())["paths"]
    probes = [
        ("rows_baseline", "none", True),
        ("rows_join", "high-one-touch", True),
        ("cap_only_join", "high-one-touch", False),
        ("all_originals", "all-originals", False),
    ]
    results = {}
    for name, mode, enforce_row in probes:
        outcome = [solve(r, mode, enforce_row) for r in records]
        results[name] = outcome
        print(name, Counter(r["status"] for r in outcome), flush=True)
    source_1038 = next((SWARM / "attempts").glob("attempt_0112_*/work/best_r25.ir"))
    for control in (WORK.parent / "candidate/best_4x4.ir", source_1038):
        outcome = solve(load_ir(control), "all-originals")
        assert outcome["status"] in ("FEASIBLE", "OPTIMAL") and outcome["deficient"] == 0
        results[str(control)] = outcome
        print(control.name, outcome, flush=True)
    (WORK / "joined_recolor.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()

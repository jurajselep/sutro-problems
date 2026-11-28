"""Ordered rank automaton, with exact read addresses and freely relocated writes."""
from collections import Counter
from pathlib import Path
import argparse
import json
from math import isqrt
from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
SOURCE, = HERE.parent.parent.glob("attempt_0323_*/work/traces448.json")
KEYS = "c n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25 d".split()


def ir(path):
    lines = path.read_text().splitlines()
    events = []
    for line in lines[1:-1]:
        op, args = line.split()
        d, *src = map(int, args.split(","))
        if op != "copy" and len(src) == 1:
            src.insert(0, d)
        events.append([op, d, src])
    return dict(events=events, inputs=list(map(int, lines[0].split(","))),
                exits=list(map(int, lines[-1].split(","))))


def tier(a):
    return isqrt(a - 1) + 1


def step_bound(op, ranks):
    if op == "mul":
        return 1
    return min(4, sum(ranks))


def upper(record):
    """Deterministic envelope for the exact address history."""
    memory = {}
    final = set()
    exits = set(record["exits"])
    last = {d: i for i, (_, d, *_) in enumerate(record["events"])}
    for i, (op, d, src, *_) in enumerate(record["events"]):
        reads = [memory.get(a, 0) for a in src]
        memory[d] = step_bound(op, reads)
        if d in exits and i == last[d] and memory[d] == 4:
            final.add(d)
    return sorted(final)


def solve(record, scope, seconds, typed, strict, cross_max=None, hint=False):
    events = record["events"]
    exits = set(record["exits"])
    # Addresses with no operands or exits are indistinguishable after any write.
    # Address zero denotes an unobserved destination, not a concrete read.
    observed = sorted(exits | {a for _, _, src, *_ in events for a in src})
    model = cp_model.CpModel()
    resident = dict.fromkeys(observed, 0)
    occupied = dict.fromkeys(exits, 0)
    counts = {k: [] for k in KEYS}
    writes, seals, results = [], [], []
    moved = []
    initial = set(record["inputs"])
    births = {a: [] for a in observed}
    for i, (op, original, src, *_) in enumerate(events):
        ranks = [resident[a] for a in src]
        if strict:
            for a in set(src) - initial:
                model.add(sum(births[a]) >= 1)
        r = model.new_int_var(0, 1 if op == "mul" else 4, f"r{i}")
        if op == "copy":
            model.add(r == ranks[0])
        elif op != "mul":
            model.add(r <= sum(ranks))
        results.append(r)
        if strict and op in ("add", "sub") and src[0] == src[1]:
            model.add(r == 0)
        if typed or strict:
            q = model.new_bool_var(f"q{i}")
            model.add(r > 0).only_enforce_if(q)
            model.add(r == 0).only_enforce_if(~q)
            if strict and op == "mul":
                for rank in ranks:
                    model.add(rank == 0).only_enforce_if(q)
            if typed and op == "mul":
                counts["p"].append(q)
        if typed:
            for j, (a, rank) in enumerate(zip(src, ranks)):
                v = model.new_bool_var(f"port{i}_{j}")
                model.add(rank > 0).only_enforce_if(v)
                model.add(rank == 0).only_enforce_if(~v)
                for limit, key in ((1, "q1"), (4, "q4")):
                    if a > limit:
                        counts[key].append(v)
                if op != "mul":
                    for limit, key in ((0, "n0"), (1, "n1"), (4, "n4")):
                        if a > limit:
                            counts[key].append(~v)
                elif a > 4:
                    counts["m4"].append(~v)
                if op in ("add", "sub") and a > 1:
                    lost = model.new_bool_var(f"lost{i}_{j}")
                    model.add_min_equality(lost, [v, ~q])
                    counts["d"].append(lost)

        if scope == "exact":
            domain = [original] if original in resident else [0]
        elif scope == "tier":
            # Includes a sink for each tier, even when that tier is fully
            # observed. This deliberate extra transition only weakens the model.
            domain = [0, *(a for a in observed if tier(a) == tier(original))]
        else:
            domain = [0, *observed]
        selectors = {a: model.new_bool_var(f"write{i}_{a}") for a in domain}
        model.add_exactly_one(selectors.values())
        if hint:
            preferred = original if original in selectors else 0
            model.add_hint(selectors[preferred], 1)
        seals_here = {}
        for a in domain:
            if a == 0:
                continue
            write = selectors[a]
            if tier(a) != tier(original):
                moved.append(write)
            births[a].append(write)
            after = model.new_int_var(0, 4, f"rank{i}_{a}")
            model.add(after == r).only_enforce_if(write)
            model.add(after == resident[a]).only_enforce_if(~write)
            resident[a] = after
            if a in exits:
                seal = model.new_bool_var(f"seal{i}_{a}")
                model.add_implication(seal, write)
                model.add(r == 4).only_enforce_if(seal)
                model.add(occupied[a] == 0).only_enforce_if(write)
                occupied[a] = occupied[a] + seal
                seals_here[a] = seal
        writes.append(selectors)
        seals.append(seals_here)
    for a in exits:
        model.add(occupied[a] == 1)
        model.add(resident[a] == 4)
    if typed:
        row = dict(zip(KEYS, record["row"]))
        for k in ("n0", "n1", "n4", "m4", "q4", "q1", "d"):
            model.add(sum(counts[k]) == row[k])
        model.add(sum(counts["p"]) >= row["p"])

    if cross_max is not None:
        model.add(sum(moved) <= cross_max)

    # A cut with 35 incoming cells before any high read consumes all 25
    # cheap addresses and one distinct slot per expensive suffix port.
    first_high = next(i for i, (_, _, ports, *_) in enumerate(events)
                      if any(a > 25 for a in ports))
    candidate_cuts = []
    for cut in range(first_high + 1):
        first_use = {a: len(events) for a in exits}
        for i in reversed(range(cut, len(events))):
            for a in events[i][2]:
                first_use[a] = i
        if len(first_use) != 35 or not set(range(1, 26)) <= set(first_use):
            continue
        selected = model.new_bool_var(f"cut_{cut}")
        candidate_cuts.append(selected)
        for a, i in first_use.items():
            for j in range(cut, i):
                if a in writes[j]:
                    model.add_implication(selected, ~writes[j][a])
            if a not in initial:
                model.add(sum(writes[j][a] for j in range(cut) if a in writes[j]) >= 1).only_enforce_if(selected)
    if not candidate_cuts:
        return {"status": "INFEASIBLE", "reason": "no 35-address suffix before the first high read"}
    model.add_bool_or(candidate_cuts)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 2
    solver.parameters.random_seed = 513
    status = solver.solve(model)
    info = dict(status=solver.status_name(status))
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        info["writes"] = [next(a for a, b in s.items() if solver.value(b)) for s in writes]
        info["cross_tier_writes"] = sum(solver.value(b) for b in moved)
        assert cross_max is None or info["cross_tier_writes"] <= cross_max
        info["ranks"] = [solver.value(r) for r in results]
        info["seals"] = [(i, a) for i, s in enumerate(seals) for a, b in s.items() if solver.value(b)]
        mask = 0
        info["masks"] = [mask]
        for _, a in info["seals"]:
            mask |= 1 << record["exits"].index(a)
            info["masks"].append(mask)
        replay(record, info, scope, typed, strict)
    return info


def replay(record, path, scope, typed, strict):
    """Independently check each read, replacement and seal of a solver witness."""
    events = record["events"]
    writes, ranks = path["writes"], path["ranks"]
    assert len(events) == len(writes) == len(ranks)
    seals = dict(path["seals"])
    assert len(seals) == len(path["seals"])
    exits = set(record["exits"])
    observed = exits | {a for _, _, src, *_ in events for a in src}
    memory = dict.fromkeys(record["inputs"], 0)
    occupied = set()
    counts = Counter()
    for i, ((op, original, src, *_), d, r) in enumerate(zip(events, writes, ranks)):
        if strict:
            assert all(a in memory for a in src)
        read = [memory.get(a, 0) for a in src]
        assert 0 <= r <= step_bound(op, read)
        if op == "copy":
            assert r == read[0]
        if strict and op == "mul" and r:
            assert not any(read)
        if strict and op in ("add", "sub") and src[0] == src[1]:
            assert r == 0
        if scope == "exact":
            assert d == (original if original in observed else 0)
        if scope == "tier" and d:
            assert tier(d) == tier(original)
        assert d not in occupied
        if d:
            memory[d] = r
        if i in seals:
            assert d == seals[i] and d in exits and r == 4
            occupied.add(d)

        counts["p"] += op == "mul" and r != 0
        for a, u in zip(src, read):
            counts["q1"] += a > 1 and u != 0
            counts["q4"] += a > 4 and u != 0
            counts["n0"] += op != "mul" and u == 0
            counts["n1"] += op != "mul" and a > 1 and u == 0
            counts["n4"] += op != "mul" and a > 4 and u == 0
            counts["m4"] += op == "mul" and a > 4 and u == 0
            counts["d"] += op in ("add", "sub") and a > 1 and u != 0 and r == 0
    assert occupied == exits and all(memory[a] == 4 for a in exits)
    assert path["cross_tier_writes"] == sum(
        d != 0 and tier(d) != tier(event[1]) for event, d in zip(events, writes))
    masks = [0]
    for _, a in path["seals"]:
        masks.append(masks[-1] | (1 << record["exits"].index(a)))
    assert path["masks"] == masks
    if typed:
        row = dict(zip(KEYS, record["row"]))
        assert counts["p"] >= row["p"]
        assert all(counts[k] == row[k] for k in ("n0", "n1", "n4", "m4", "q4", "q1", "d"))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--untyped", action="store_true")
    args = parser.parse_args()
    records = json.loads(SOURCE.read_text())["paths"]
    joined = json.loads((HERE / "join_probe.json").read_text())
    output = {}
    for item in joined["archive"]:
        if not item["profiles"]:
            continue
        i = item["index"]
        record = records[i]
        high_reads = [a for _, _, src, *_ in record["events"] for a in src if a > 25]
        high_reads.extend(a for a in record["exits"] if a > 25)
        assert len(high_reads) == 10
        if len(set(high_reads)) < 10:
            output[i] = {"status": "INFEASIBLE", "reason": "repeated high address"}
        else:
            output[i] = solve(record, "free", 8, not args.untyped, True)
        print(i, output[i]["status"], output[i].get("reason", ""), flush=True)
    filename = "cut_model_untyped.json" if args.untyped else "cut_model.json"
    (HERE / filename).write_text(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()

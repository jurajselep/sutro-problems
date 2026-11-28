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
                if a > 1:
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
            counts["d"] += a > 1 and u != 0 and r == 0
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
    parser.add_argument("--scope", choices=("upper", "exact", "tier", "free"), default="upper")
    parser.add_argument("--seconds", type=float, default=4)
    parser.add_argument("--typed", action="store_true")
    parser.add_argument("--strict", action="store_true")
    parser.add_argument("--control", action="store_true")
    parser.add_argument("--cross-max", type=int)
    parser.add_argument("--hint", action="store_true")
    parser.add_argument("--rows", type=int, nargs="*")
    args = parser.parse_args()
    records = json.loads(SOURCE.read_text())["paths"]
    control = ir(HERE.parent / "candidate" / "best_4x4.ir")
    assert sum(tier(a) for e in control["events"] for a in e[2]) + sum(map(tier, control["exits"])) == 665
    assert all(sum(tier(a) for e in r["events"] for a in e[2]) + sum(map(tier, r["exits"])) == 448 for r in records)
    if args.scope == "upper":
        assert len(upper(control)) == 16
        result = [upper(r) for r in records]
        print("665 control: 16/16 capable final writes")
        print("448 rows, capable final writes:", Counter(map(len, result)))
        print(result)
        return
    result = {}
    indices = range(len(records)) if args.rows is None else args.rows
    if args.control:
        print(solve(control, args.scope, args.seconds, False, args.strict)["status"])
        return
    name = args.scope + ("-typed" if args.typed else "") + ("-strict" if args.strict else "")
    if args.cross_max is not None:
        name += f"-cross{args.cross_max}"
    if args.hint:
        name += "-hint"
    path = HERE / f"{name}.json"
    for i in indices:
        info = solve(records[i], args.scope, args.seconds, args.typed, args.strict, args.cross_max, args.hint)
        result[i] = info
        print(i, info["status"], flush=True)
        path.write_text(json.dumps(result, indent=2) + "\n")
    print(Counter(info["status"] for info in result.values()))


if __name__ == "__main__":
    main()

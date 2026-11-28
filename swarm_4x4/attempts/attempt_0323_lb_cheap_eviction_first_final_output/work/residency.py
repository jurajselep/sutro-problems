"""Construct witnesses for the typed original-version projection of the 448 rows."""
from collections import Counter
from pathlib import Path
from math import isqrt
import hashlib
import json
import sys

from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.operand_groups import strict_groups

INPUTS = tuple(range(1, 33))
EXITS = (*range(7, 16), 17, 5, 6, 3, 4, 2, 1)
CAPS = (4, 9, 16, 25)
COUNTERS = "n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25 d".split()


def selected_rows():
    attempts = ROOT / "attempts"
    receipt = json.loads(next(attempts.glob("attempt_0219*/work/frontier.json")).read_text())["caps"][0]
    raw = next(attempts.glob("attempt_0224*/work/rows448.txt")).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == receipt["rows_sha256"]
    fields = ("frequent", "products", "distinct_min", "distinct_max")
    groups = {tuple(entry[k] for k in fields) for entry in receipt["groups"] if entry["surviving_directions"]}
    rows = []
    for line in raw.splitlines():
        row = tuple(map(int, line.split()))
        group, = strict_groups([row], frequent_surplus=True, small_product_visibility=True)
        if tuple(group[k] for k in fields) in groups:
            rows.append(row)
    assert len(set(rows)) == len(rows) == receipt["surviving_rows"] == 21
    return rows


def build(row, exits):
    c, n0, n1, n4, m4, q4, t0, products, q1, e4, r9, r16, r25, d = row
    inputs = INPUTS if n1 - n4 >= 3 else (*INPUTS[:3], *INPUTS[4:], 36)
    frequent = tuple(range(5, 5 + c))
    quad_scratch = tuple(range(33, 33 + q4))
    pure_scratch = tuple(range(33 + q4, 36 - int(36 in inputs)))
    pad = 37
    model = cp_model.CpModel()
    cells = dict.fromkeys(inputs, False)
    events = []
    reads = []
    unmodified = set(inputs)
    original_reads = {a: [] for a in inputs}
    selected = []

    def event(op, dst, sources, result, final=False):
        addresses = []
        for choices in sources:
            if isinstance(choices, int):
                choices = [choices]
            choices = sorted(set(choices))
            assert choices
            flags = {cells[a] for a in choices}
            assert len(flags) == 1
            flag, = flags
            if len(choices) == 1:
                a, = choices
                reads.append((1, a, flag, op, result))
                if a in unmodified and op != "mul":
                    original_reads[a].append(1)
                addresses.append(a)
            else:
                options = {a: model.new_bool_var(f"read_{len(reads)}_{a}") for a in choices}
                model.add_exactly_one(options.values())
                reads.extend((v, a, flag, op, result) for a, v in options.items())
                for a, v in options.items():
                    if a in unmodified and op != "mul":
                        original_reads[a].append(v)
                addresses.append(options)
        events.append((op, dst, addresses, result, final))
        cells[dst] = result
        unmodified.discard(dst)

    # Read the original versions of the cheap inputs before any cheap write.
    for a in range(1, 5):
        if a in inputs:
            event("copy", pad, [a], False)
        else:
            event("copy", a, [1], False)
    # All high scratch values are born from cheap reads.
    for a in pure_scratch:
        event("copy", a, [1], False)
    for a in quad_scratch:
        event("mul", a, [1, 3], True)
    pivot = len(events)
    locked = set()
    forced = list(a for a in frequent for _ in range(4))
    spill_exits = exits[-q4:] if q4 >= 3 else (*exits[:q4 - 1], 1)
    scratch = dict(zip(spill_exits, quad_scratch))
    extra_idx = next(i for i, a in enumerate(exits) if a not in scratch)

    def pure_choices():
        return [a for a, q in cells.items()
                if a > 1 and a != pad and not q and a not in frequent and a not in locked]

    def mul(dst):
        if forced:
            choices = forced.pop(0)
        else:
            bands = {}
            for a in pure_choices():
                if a <= 25:
                    bands.setdefault(isqrt(a - 1) + 1, a)
                elif a not in unmodified:
                    bands[a] = a
            choices = list(bands.values())
        event("mul", dst, [1, choices], True)

    def restore():
        event("copy", 1, [pure_choices()], False)

    for idx, exit in enumerate(exits):
        acc = scratch.get(exit, 2)
        if exit not in scratch:
            mul(acc)
        if idx == extra_idx:
            assert acc == 2
            for _ in range(products - 32):
                mul(1)
                event("add", acc, [1, acc], True)
                restore()
        mul(1)
        if idx == extra_idx:
            for _ in range(d // 2):
                event("add", pad, [2, 2], False)
            if d % 2:
                event("add", pad, [1, 2], False)
            qpad = len(events)
        event("add", exit, [1, acc], True, True)
        locked.add(exit)
        if exit != 1:
            restore()

    temp = len(events)
    for a, limit in ((1, t0 - n0 - 2 * products - q1), (2, q1)):
        charged = sum(v for v, address, q, _, _ in reads
                      if q and (address == 1 if a == 1 else address > 1))
        if limit < charged:
            return None, f"negative quadratic padding at {a}: {limit - charged}"
        for _ in range(limit - charged):
            reads.append((1, a, True, "copy", True))
            events.append(("copy", pad, [a], True, False))
    extra_events = events[temp:]
    del events[temp:]
    events[qpad:qpad] = extra_events

    # Extra nonmultiplication reads are chosen at a pre-overwrite boundary.
    n_count = sum(len(src) for op, _, src, q, _ in events
                  if op == "copy" and not q)
    if n_count > n0:
        return None, f"too many mandatory nonmul reads: {n_count}"
    fillers = {
        a: model.new_int_var(0, n0 - n_count, f"filler_{a}")
        for a in (*[a for a in inputs if a not in frequent], *pure_scratch)
    }
    model.add(sum(fillers.values()) == n0 - n_count)
    for a, multiplicity in fillers.items():
        reads.append((multiplicity, a, False, "copy", False))
        if a in original_reads:
            original_reads[a].append(multiplicity)

    def constrain(predicate, count):
        model.add(sum(v for v, address, quad, op, result in reads
                      if predicate(address, quad, op, result)) == count)

    for cap, count in ((0, n0), (1, n1), (4, n4)):
        constrain(lambda a, q, op, _: a > cap and not q and op != "mul", count)
    constrain(lambda a, q, op, _: a > 4 and not q and op == "mul", m4)
    constrain(lambda a, q, op, r: a > 4 and q, q4)
    constrain(lambda a, q, op, r: a > 1 and q, q1)
    constrain(lambda a, q, op, r: a > 1 and q and not r, d)
    for cap, count in zip(CAPS[1:], (r9, r16, r25)):
        constrain(lambda a, q, op, r: a > cap, count - sum(a > cap for a in exits))
    model.add(sum(v for v, *_ in reads) == t0)
    # Saturate the ten high reads with ten distinct versions.
    for a in (*range(26, 33), *quad_scratch, *pure_scratch, *([36] if 36 in inputs else [])):
        constrain(lambda addr, q, op, r: addr == a, 1)

    for a, variants in original_reads.items():
        model.add(sum(variants) >= 1 if a not in frequent else sum(variants) == 0)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 4
    solver.parameters.max_time_in_seconds = 8
    status = solver.solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, solver.status_name(status)
    for op, dst, sources, result, final in events:
        concrete = [a if isinstance(a, int) else next(k for k, v in a.items() if solver.value(v))
                    for a in sources]
        selected.append((op, dst, concrete, result, final))
    selected[pivot:pivot] = [
        ("copy", pad, [a], False, False)
        for a, multiplicity in fillers.items()
        for _ in range(solver.value(multiplicity))
    ]
    return (selected, inputs), None


def replay(events, inputs, exits):
    memory = dict.fromkeys(inputs, False)
    original = set(inputs)
    credit = dict.fromkeys(inputs, 0)
    nonmul_first_version = set()
    locks = set()
    counters = Counter()
    masks = [0]
    output_masks = [0]
    observed = []
    for op, dst, sources, result, final in events:
        assert dst not in locks
        assert len(sources) == (1 if op == "copy" else 2)
        flags = []
        for a in sources:
            q = memory[a]
            flags.append(q)
            counters["cost"] += isqrt(a - 1) + 1
            counters["t0"] += 1
            for cap in CAPS[1:]:
                counters[f"r{cap}"] += a > cap
            if q:
                counters["q1"] += a > 1
                counters["q4"] += a > 4
                counters["d"] += a > 1 and not result
            elif op == "mul":
                counters["m4"] += a > 4
            else:
                counters["n0"] += 1
                counters["n1"] += a > 1
                counters["n4"] += a > 4
            if a in original:
                assert not q
                credit[a] = min(4, credit[a] + (1 if op == "mul" else 4))
                if op != "mul":
                    nonmul_first_version.add(a)
        if op == "copy":
            assert result == flags[0]
        elif op == "mul":
            assert not any(flags) and sources[0] != sources[1]
            counters["p"] += result
        elif result:
            assert any(flags) and sources[0] != sources[1]
        observed.append((dst, op, list(zip(sources, flags)), result))
        if dst in original:
            assert credit[dst] == 4
            original.remove(dst)
        memory[dst] = result
        if final:
            assert dst in exits and result
            locks.add(dst)
            masks.append(sum(1 << (a - 1) for a in locks if a <= 4))
            output_masks.append(sum(1 << j for j, a in enumerate(exits) if a in locks))
    assert locks == set(exits) and all(v == 4 for v in credit.values())
    live = set(exits)
    essential = 0
    for dst, op, sources, result in reversed(observed):
        if dst in live:
            live.remove(dst)
            if result:
                if op == "mul":
                    essential += 1
                else:
                    live.update(a for a, flag in sources if flag)
    assert essential == counters["p"]
    for a in exits:
        counters["cost"] += isqrt(a - 1) + 1
        counters["e4"] += a > 4
        for cap in CAPS[1:]:
            counters[f"r{cap}"] += a > cap
    return (len(inputs) - len(nonmul_first_version), *(counters[k] for k in COUNTERS)), counters["cost"], masks, output_masks


def main():
    records = []
    for row in selected_rows():
        exits = EXITS
        witness, problem = build(row, exits)
        if witness is None:
            exits = tuple(16 if a == 9 else a for a in EXITS)
            witness, second = build(row, exits)
            print(row, f"first layout {problem}, second layout {second or 'feasible'}")
            if witness is None:
                continue
        events, inputs = witness
        observed, cost, masks, output_masks = replay(events, inputs, exits)
        assert observed == row and cost == 448, (observed, row, cost)
        records.append(dict(row=row, inputs=inputs, exits=exits, events=events, masks=masks, output_masks=output_masks))
    print(f"Replayed {len(records)}/21 rows at exact cost 448.")
    (HERE / "traces448.json").write_text(json.dumps(dict(exits=EXITS, paths=records)) + "\n")


if __name__ == "__main__":
    main()

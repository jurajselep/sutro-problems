"""Integer screens on one product timeline, with unknown output tags."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random

from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
PEERS = HERE.parent.parent
ARCHIVE, = PEERS.glob("attempt_0323_*/work/traces448.json")
SPECTRUM, = PEERS.glob("attempt_0403_*/work/tag_spectrum.json")
UNITS = [1 << i for i in range(16)]
INPUTS = (1 << 32) - 1
RNG = random.Random(480)
PENCILS = list(combinations(UNITS, 3)) + [(18, 260, 576)]
PENCILS += [tuple(RNG.sample(UNITS + [x ^ y for x, y in combinations(UNITS, 2)], 3))
            for _ in range(112)]


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def target(mask, restriction):
    rows = [0] * 32
    for o in bits(mask):
        i, j = divmod(o, 4)
        for k in range(4):
            a, b = 4*i+k, 16+4*k+j
            if restriction & (1 << a) and restriction & (1 << b):
                rows[a] ^= 1 << b
                rows[b] ^= 1 << a
    return rows


def pencil(a, b, c):
    return ([y << 32 | z << 64 for y, z in zip(c, b)]
            + [x | z << 64 for x, z in zip(c, a)]
            + [x | y << 32 for x, y in zip(b, a)])


def restrictions(events, inputs):
    yield INPUTS
    # At each arrival cut, the prior products vanish on as-yet unread inputs
    # plus at most one additional coordinate.
    unread = INPUTS
    initial = {a: 1 << i for i, a in enumerate(inputs)}
    for op, dst, sources, *_ in events:
        for a in sources:
            unread &= ~initial.get(a, 0)
        initial.pop(dst, None)
        if op == "mul" and 3 <= unread.bit_count() <= 23:
            yield unread
            for extra in list(bits(INPUTS ^ unread))[::7]:
                yield unread | 1 << extra


def trace_info(record, known_ancestry):
    events, inputs, exits = [record[k] for k in ("events", "inputs", "exits")]
    finishes = {a: t for t, (_, a, *_) in enumerate(events)}
    deadlines = [finishes[a] for a in exits]
    memory = {a: 1 << i for i, a in enumerate(inputs)}
    initial = dict(memory)
    arrived = 0
    products = []
    for t, (op, dst, sources, *_) in enumerate(events):
        src = [memory[a] for a in sources]
        for a in sources:
            arrived |= initial.get(a, 0)
        if op == "mul":
            a, b = src if known_ancestry else (arrived, arrived)
            avail = sum(1 << i for i, d in enumerate(deadlines) if t <= d)
            products.append((a, b, avail))
            memory[dst] = 0
        else:
            memory[dst] = src[0] if op == "copy" else src[0] | src[1]
        initial.pop(dst, None)
    return products, list(dict.fromkeys(restrictions(events, inputs)))


def constraints(products, projections, mode):
    masks = UNITS + [x ^ y for x, y in combinations(UNITS, 2)] + [18, 260, 576]
    for coords in projections:
        restricted = coords != INPUTS
        if restricted and mode in ("base", "unrestricted"):
            continue
        eligible = []
        for j, (a, b, avail) in enumerate(products):
            a, b = a & coords, b & coords
            if a and b and (a | b).bit_count() >= 2:
                eligible.append((j, avail))
        matrices = {m: target(m, coords) for m in masks}
        for m, matrix in matrices.items():
            floor = rank(matrix) // 2
            if floor:
                yield coords, (m,), floor, tuple(j for j, a in eligible if a & m)
        if mode != "joint" and (restricted or mode != "unrestricted"):
            continue
        for triple in PENCILS:
            floor = (rank(pencil(*(matrices[m] for m in triple))) + 3) // 4
            if floor:
                a,b,c = triple
                yield coords, triple, floor, tuple(j for j, m in eligible if m & (a|b|c))


def solve(products, projections, mode, fixed=None):
    cuts = {}
    for coords, masks, floor, slots in constraints(products, projections, mode):
        possible = len(slots) if fixed is None else sum(
            any((fixed[j] & m).bit_count() % 2 for m in masks) for j in slots)
        if floor > possible:
            return "COUNT_INFEASIBLE", dict(coords=coords, masks=masks, floor=floor, possible=possible)
        key = (masks, slots)
        cuts[key] = max(cuts.get(key, 0), floor)
    if fixed is not None:
        return "FIXED_FEASIBLE", len(cuts)
    model = cp_model.CpModel()
    from functools import cache

    @cache
    def bit(j, i):
        return model.new_bool_var(f"tag_{j}_{i}") if products[j][2] >> i & 1 else 0

    @cache
    def parity(j, mask):
        terms = [bit(j, i) for i in bits(mask & products[j][2])]
        if len(terms) <= 1:
            return terms[0] if terms else 0
        out = model.new_bool_var(f"xor_{j}_{mask}")
        model.add_bool_xor(terms + [out.Not()])
        return out

    @cache
    def active(j, masks):
        terms = list(dict.fromkeys(p for m in masks if not isinstance((p := parity(j, m)), int)))
        if len(terms) <= 1:
            return terms[0] if terms else 0
        out = model.new_bool_var(f"active_{j}_{masks}")
        model.add_max_equality(out, terms)
        return out

    for (masks, slots), floor in cuts.items():
        model.add(sum(active(j, masks) for j in slots) >= floor)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 1.0
    solver.parameters.num_search_workers = 1
    status = solver.solve(model)
    return solver.status_name(status), len(cuts)


def control():
    lines = (HERE.parent / "candidate/best_4x4.ir").read_text().splitlines()
    inputs = list(map(int, lines[0].split(",")))
    exits = list(map(int, lines[-1].split(",")))
    events = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *sources = map(int, args.split(","))
        events.append((op, dst, sources))
    tags = next(x["tags"] for x in json.loads(SPECTRUM.read_text())["controls"] if x["cost"] == 665)
    return dict(inputs=inputs, exits=exits, events=events), tags


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--ancestry", action="store_true")
    args = parser.parse_args()
    record, tags = control()
    products, projections = trace_info(record, args.ancestry)
    assert len(tags) == len(products)
    assert all(not tag & ~a for tag, (_, _, a) in zip(tags, products, strict=True))
    result = solve(products, projections, "joint", tags)
    print("665 fixed control", result, flush=True)
    assert result[0] == "FIXED_FEASIBLE"
    rows = json.loads(ARCHIVE.read_text())["paths"]
    modes = ("base", "scalar", "unrestricted", "joint")
    stats = {m: Counter() for m in modes}
    output = []
    for i, record in enumerate(rows):
        products, projections = trace_info(record, args.ancestry)
        result = {m: solve(products, projections, m) for m in modes}
        for m, (status, _) in result.items():
            stats[m][status] += 1
        output.append(dict(row=record["row"], result=result))
        print(i, result, flush=True)
    print(stats, flush=True)
    (HERE / ("pencils-ancestry.json" if args.ancestry else "pencils-arrival.json")).write_text(
        json.dumps(output, indent=2) + "\n")


if __name__ == "__main__":
    main()

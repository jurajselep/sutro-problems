"""Exact sign-lift test for fixed v0 ADD/SUB source topology."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement
from math import isqrt
from pathlib import Path


def parse(path):
    first, *ops, last = Path(path).read_text().strip().splitlines()
    inputs, outputs = (list(map(int, line.split(","))) for line in (first, last))
    instructions = []
    for line in ops:
        op, args = line.split()
        d, *src = map(int, args.split(","))
        if op != "copy" and len(src) == 1:
            src.insert(0, d)
        instructions.append((op, d, *src))
    return inputs, instructions, outputs


def combine(a, b, sign):
    result = a.copy()
    for mon, coeff in b.items():
        result[mon] = result.get(mon, 0) + sign * coeff
    return {mon: c for mon, c in result.items() if c}


def multiply(a, b):
    result = Counter()
    for mon_a, val_a in a.items():
        for mon_b, val_b in b.items():
            assert len(mon_a) + len(mon_b) <= 2
            result[tuple(sorted(mon_a + mon_b))] += val_a * val_b
    return {mon: c for mon, c in result.items() if c}


def replay(trace, flips=()):
    inputs, ops, outputs = trace
    memory = {address: {(i,): 1} for i, address in enumerate(inputs)}
    states = []
    for i, (op, dest, *src) in enumerate(ops):
        states.append(memory.copy())
        a = memory[src[0]]
        if op == "copy":
            result = a
        elif op == "mul":
            result = multiply(a, memory[src[1]])
        else:
            result = combine(a, memory[src[1]], 1 if (op == "add") ^ (i in flips) else -1)
        memory[dest] = result
    return [memory[a] for a in outputs], states


def carry(result, target):
    return {(i, mon): c // 2 for i, (got, want) in enumerate(zip(result, target))
            for mon, c in combine(got, want, -1).items() if check_even(c)}


def check_even(c):
    assert c % 2 == 0, "the trace differs already modulo two"
    return c % 4 != 0


def encode(carry_vector, coordinates):
    return sum(1 << coordinates.setdefault(key, len(coordinates)) for key in carry_vector)


def reduce(vector, basis):
    choice = 0
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            break
        row, mask = basis[pivot]
        vector ^= row
        choice ^= mask
    return vector, choice


def add_column(vector, basis, column):
    row, mask = reduce(vector, basis)
    if row:
        basis[row.bit_length() - 1] = row, mask ^ (1 << column)


def polarization_probe(trace, states, expected, editable, basis, coordinates, scratch):
    """Use (a+b)^2-a^2-b^2 to inject a carry with every sign editable."""
    inputs, ops, outputs = trace
    counts = Counter()
    first = {}
    for i, (op, dst, *src) in enumerate(ops):
        if op != "mul":
            continue
        for a in src:
            for b, poly in states[i].items():
                if b == a or len(poly) != 1 or len(next(iter(poly))) != 1:
                    continue
                if next(iter(poly.values())) != 1:
                    continue
                s, q, r, t, p = range(scratch, scratch + 5)
                gadget = [("add", s, a, b), ("mul", q, s, s),
                          ("mul", r, a, a), ("mul", t, b, b),
                          ("sub", q, q, r), ("sub", q, q, t),
                          ("mul", p, *src), ("add", dst, p, q)]
                mutated = inputs, ops[:i] + gadget + ops[i+1:], outputs
                observed, _ = replay(mutated)
                target = encode(carry(observed, expected), coordinates)
                local_editable = [i, i+4, i+5, i+7]
                local_basis = basis.copy()
                for column, instr in enumerate(local_editable, len(editable)):
                    altered, _ = replay(mutated, {instr})
                    add_column(encode(carry(altered, observed), coordinates), local_basis, column)
                residue, mask = reduce(target, local_basis)
                kind = "obstructed" if residue else "repairable" if target else "already-correct"
                counts[kind] += 1
                originals = [n + 7 * (n > i) for n in editable]
                if kind not in first:
                    first[kind] = (i, a, b)
                    # Recompute every sensitivity column directly for the first
                    # instance of each result, independently of column reuse.
                    direct_basis = {}
                    for column, instr in enumerate(originals + local_editable):
                        altered, _ = replay(mutated, {instr})
                        add_column(encode(carry(altered, observed), coordinates), direct_basis, column)
                    assert direct_basis == local_basis
                if not residue:
                    full_editable = originals + local_editable
                    flips = {n for j, n in enumerate(full_editable) if mask >> j & 1}
                    repaired, _ = replay(mutated, flips)
                    assert not carry(repaired, expected)
    print(f"  fully editable square-polarization faults: {dict(counts)}; first examples (instruction, source, donor): {first}")


def parity(poly):
    return frozenset(mon for mon, coefficient in poly.items() if coefficient % 2)


def signed_lift_by_columns(trace, expected, editable):
    observed, _ = replay(trace)
    coordinates, basis = {}, {}
    target = encode(carry(observed, expected), coordinates)
    if target:
        for column, instr in enumerate(editable):
            altered, _ = replay(trace, {instr})
            add_column(encode(carry(altered, observed), coordinates), basis, column)
    residue, mask = reduce(target, basis)
    if residue:
        return "obstructed", False
    flips = {n for j, n in enumerate(editable) if mask >> j & 1}
    repaired, _ = replay(trace, flips)
    assert not carry(repaired, expected)
    return "repairable" if target else "already-mod4", repaired == expected


def sensitivity_rows(trace, states, editable):
    """Propagate all binary derivatives together, one sign bit per coefficient."""
    inputs, ops, outputs = trace
    columns = {instr: 1 << i for i, instr in enumerate(editable)}
    derivative = {a: {} for a in inputs}
    for i, ((op, dest, *src), state) in enumerate(zip(ops, states)):
        a = src[0]
        da = derivative[a]
        if op == "copy":
            derivative[dest] = da
            continue
        b = src[1]
        db = derivative[b]
        if op == "mul":
            result = {}
            for binary, diff in ((parity(state[a]), db), (parity(state[b]), da)):
                for mon in binary:
                    for other, mask in diff.items():
                        product = tuple(sorted(mon + other))
                        result[product] = result.get(product, 0) ^ mask
        else:
            result = da.copy()
            for mon, mask in db.items():
                result[mon] = result.get(mon, 0) ^ mask
            bit = columns.get(i, 0)
            if bit:
                for mon in parity(state[b]):
                    result[mon] = result.get(mon, 0) ^ bit
        derivative[dest] = {mon: bits for mon, bits in result.items() if bits}
    return {(i, mon): mask for i, a in enumerate(outputs) for mon, mask in derivative[a].items()}


def signed_lift(trace, expected, editable):
    observed, states = replay(trace)
    delta = carry(observed, expected)
    if not delta:
        return "already-mod4", observed == expected
    rows = sensitivity_rows(trace, states, editable)
    pivots = {}
    for coordinate in rows.keys() | delta.keys():
        row = rows.get(coordinate, 0)
        bit = int(coordinate in delta)
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row, bit
                break
            previous, previous_bit = pivots[pivot]
            row ^= previous
            bit ^= previous_bit
        if not row and bit:
            return "obstructed", False
    sign_mask = 0
    for pivot, (row, bit) in sorted(pivots.items()):
        sign_mask |= (bit ^ ((row & sign_mask).bit_count() % 2)) << pivot
    flips = {n for j, n in enumerate(editable) if sign_mask >> j & 1}
    repaired, _ = replay(trace, flips)
    assert not carry(repaired, expected)
    return "repairable", repaired == expected


def live_substitution_probe(trace, states, expected, editable):
    """Try all sign-distinct, parity-equal live replacements at MUL sources."""
    inputs, ops, outputs = trace
    counts = Counter()
    first = {}
    for i, (op, dst, *src) in enumerate(ops):
        if op != "mul":
            continue
        for port, source in enumerate(src):
            original = states[i][source]
            for donor, replacement in states[i].items():
                if original == replacement or parity(original) != parity(replacement):
                    continue
                new_sources = src.copy()
                new_sources[port] = donor
                mutated = inputs, ops[:i] + [(op, dst, *new_sources)] + ops[i+1:], outputs
                kind, _ = signed_lift(mutated, expected, editable)
                counts[kind] += 1
                first.setdefault(kind, (i, source, donor))
    print(f"  same-parity live substitutions without inserted ops: {dict(counts)}; first examples (instruction, source, donor): {first}")


def add_source_probe(trace, states, expected, editable):
    """Try alternate same-parity ADD/SUB source pairs without inserting operations."""
    inputs, ops, outputs = trace
    counts = Counter()
    first = {}
    liftable = []
    for i in editable:
        op, dst, *src = ops[i]
        old_src = tuple(src)
        memory = states[i]
        old_pattern = parity(memory[src[0]]) ^ parity(memory[src[1]])
        available = [(a, parity(p), max(map(len, p), default=0)) for a, p in memory.items()]
        old_degrees = sorted(max(map(len, memory[a]), default=0) for a in src)
        for (a, mx, dx), (b, my, dy) in combinations_with_replacement(available, 2):
            if mx ^ my != old_pattern or sorted((dx, dy)) != old_degrees:
                continue
            if sorted((a, b)) == sorted(old_src):
                continue
            for x, y in [(a, b), (b, a)] if a != b else [(a, b)]:
                if memory[x] == memory[src[0]] and memory[y] == memory[src[1]]:
                    continue
                mutated = inputs, ops[:i] + [(op, dst, x, y)] + ops[i+1:], outputs
                kind, exact = signed_lift(mutated, expected, editable)
                if kind != "obstructed":
                    liftable.append((i, (op, dst, x, y)))
                counts[kind] += 1
                if kind not in first:
                    assert kind == signed_lift_by_columns(mutated, expected, editable)[0]
                    first[kind] = (i, old_src, (x, y))
                cost_delta = sum(isqrt(n-1) for n in (x, y)) - sum(isqrt(n-1) for n in old_src)
                if cost_delta < 0:
                    counts["cheaper-" + kind] += 1
                if exact:
                    counts["replay-exact"] += 1
    print(f"  same-parity ADD/SUB pair substitutions: {dict(counts)}; first examples: {first}")

    counts.clear()
    first.clear()
    for j, (i, replacement) in enumerate(liftable):
        for k, second in liftable[j+1:]:
            if k == i:
                continue
            mutated_ops = ops.copy()
            mutated_ops[i], mutated_ops[k] = replacement, second
            mutated = inputs, mutated_ops, outputs
            kind, exact = signed_lift(mutated, expected, editable)
            counts[kind] += 1
            if kind not in first:
                assert kind == signed_lift_by_columns(mutated, expected, editable)[0]
                first[kind] = ((i, replacement), (k, second))
            if exact:
                counts["replay-exact"] += 1
    print(f"  pairs of individually liftable substitutions: {dict(counts)}; first examples: {first}")


def test(path, squares, live):
    trace = parse(path)
    inputs, ops, outputs = trace
    expected = [{(4*i+k, 16+4*k+j): 1 for k in range(4)}
                for i in range(4) for j in range(4)]
    result, states = replay(trace)
    assert result == expected
    editable = [i for i, op in enumerate(ops) if op[0] in ("add", "sub")]
    basis, coordinates = {}, {}
    for column, i in enumerate(editable):
        perturbed, _ = replay(trace, {i})
        add_column(encode(carry(perturbed, result), coordinates), basis, column)
    print(f"{path}: exact positive control; {len(editable)} signs, sensitivity rank {len(basis)}")

    counts = Counter()
    example = {}
    scratch = 1 + max(outputs + inputs + [a for op in ops for a in op[1:]])
    for i, (op, dst, *src) in enumerate(ops):
        if op != "mul":
            continue
        for port, address in enumerate(src):
            for donor, polynomial in states[i].items():
                if len(polynomial) != 1 or next(iter(polynomial.values())) != 1:
                    continue
                if len(next(iter(polynomial))) != 1:
                    continue
                injected = src.copy()
                injected[port] = scratch + 1
                modified = ops[:i] + [("add", scratch, donor, donor),
                                      ("add", scratch + 1, address, scratch),
                                      ("mul", dst, *injected)] + ops[i+1:]
                faulty = inputs, modified, outputs
                observed, _ = replay(faulty)
                target = encode(carry(observed, result), coordinates)
                residue, mask = reduce(target, basis)
                kind = "obstructed" if residue else "repairable" if target else "already-correct"
                counts[kind] += 1
                example.setdefault(kind, (i, port, donor))
                if not residue:
                    flips = {n + 2 * (n >= i) for j, n in enumerate(editable) if mask >> j & 1}
                    repaired, _ = replay(faulty, flips)
                    assert not carry(repaired, result)
    print(f"  parity-preserving faults: {dict(counts)}; first examples (instruction, port, donor address): {example}")
    if live:
        live_substitution_probe(trace, states, expected, editable)
        add_source_probe(trace, states, expected, editable)
    if squares:
        polarization_probe(trace, states, expected, editable, basis, coordinates, scratch)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("ir", nargs="+")
    parser.add_argument("--squares", action="store_true")
    parser.add_argument("--live", action="store_true")
    args = parser.parse_args()
    for path in args.ir:
        test(path, args.squares, args.live)

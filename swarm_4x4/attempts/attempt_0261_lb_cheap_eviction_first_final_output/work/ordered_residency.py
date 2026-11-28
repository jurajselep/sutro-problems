"""Construct and replay ordered 36-cell paths on the screened 448 frontier."""
from collections import Counter
from dataclasses import dataclass
from itertools import permutations
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
PORTS = (0, 1, 2, 3, 16, 20, 24, 28, 17, 21, 25, 29)
N = len(PORTS)
EXITS = (5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20, 3, 4, 2, 1)
BOUNDS = (9, 16, 25)


@dataclass(frozen=True)
class Value:
    quadratic: bool
    linear: int
    alternating: int


def linear(mask):
    return Value(False, mask, 0)


def product(left, right):
    return sum((((left >> a) & (right >> b) & 1) ^ ((left >> b) & (right >> a) & 1)) << (N*a+b)
               for a in range(N) for b in range(N))


PLAIN = linear(0)
QUAD = Value(True, 0, 0)
TARGETS = tuple(Value(True, 0, sum(product(1 << k, 1 << (k+4+4*j)) for k in range(4)))
                for j in range(2))
TRACKED = 36
# Addresses for ordinary linear values and quadratic spills by band.
PURE_SLOTS = (8, 15, 21, 36)
QUAD_SLOTS = (9, 16, 22, 36)
SEEDS = (1, 26, 27, 28, 23, 29, 30, 31, 32, 33, 34, 35)
INITIAL = {1: linear(1), **{a: PLAIN for a in (2, 3, 4, *PURE_SLOTS)}}
INITIAL.update({address: linear(1 << j) for j, address in enumerate(SEEDS)})
for address in range(1, 50):
    if len(INITIAL) == 32:
        break
    if address not in QUAD_SLOTS:
        INITIAL.setdefault(address, PLAIN)
assert len(INITIAL) == 32


def rank(tag):
    pivots = {}
    for index in range(N):
        row = (tag >> (N*index)) & ((1 << N) - 1)
        while row:
            pivot = row.bit_length()
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def construct(row):
    _, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, cancellations = row
    assert e4 == sum(a > 4 for a in EXITS)
    high_all = n4 + m4 + q4
    above9, above16, above25 = (r - sum(a > cap for a in EXITS)
                               for r, cap in zip((r9, r16, r25), BOUNDS))
    # Eleven reads fetch the projected units outside the cheapest four cells.
    band_counts = (high_all - above9, above9 - above16, above16 - above25 - 1, above25 - 10)
    assert min(band_counts) >= 0
    high = iter(band for band, count in enumerate(band_counts) for _ in range(count))

    def pure_source():
        return PURE_SLOTS[next(high)]

    save = QUAD_SLOTS[next(high)]
    late = [pure_source() for _ in range(3)]
    stages = max(0, 8 + len(late) - m4)
    spare_mul_reads = [pure_source() for _ in range(m4 - (8 - stages) - len(late))]
    events = []

    def event(op, dst, operands, result, final=None):
        events.append((op, dst, operands, result, final))

    def copy(src, dst, value):
        event("copy", dst, ((src, value),), value)

    def mul(dst, second, left=PLAIN, right=PLAIN):
        if second == 3 and spare_mul_reads:
            second = spare_mul_reads.pop()
        event("mul", dst, ((1, left), (second, right)),
              Value(True, 0, product(left.linear, right.linear)))

    accumulated = [0, 0]
    for k in range(4):
        left = linear(1 << k)
        for j, acc in enumerate((2, 4)):
            col = k + 4 + 4*j
            source, right = SEEDS[col], linear(1 << col)
            if j == 0 and k < stages:
                copy(source, 3, right)
                source = 3
            partial = acc if k == 0 else (3 if j == 0 else 1)
            term = product(left.linear, right.linear)
            event("mul", partial, ((1, left), (source, right)), Value(True, 0, term))
            if k:
                dst = EXITS[j] if k == 3 else acc
                event("add", dst, ((partial, Value(True, 0, term)),
                                   (acc, Value(True, 0, accumulated[j]))),
                      Value(True, 0, accumulated[j] ^ term), j if k == 3 else None)
            accumulated[j] ^= term
        if k < 3:
            copy(SEEDS[k + 1], 1, linear(1 << (k + 1)))
        else:
            copy(pure_source(), 1, PLAIN)
    copy(pure_source(), 3, PLAIN)
    copy(3, 4, PLAIN)

    extras = p - 36
    cheap_restores = min(extras, n1 - n4 - 1)
    high_restores = extras - cheap_restores
    restores = 4 + 1 + stages + 13 + high_restores
    for addr, count in ((1, n0 - n1), (3, n1 - n4 - 1 - cheap_restores), (None, n4 - restores)):
        assert count >= 0
        for _ in range(count):
            copy(pure_source() if addr is None else addr, 37, PLAIN)

    # Absorb spare products in the running sum of the first unselected output.
    mul(2, 3)
    for extra in range(extras):
        mul(1, 3)
        event("add", 2, ((1, QUAD), (2, QUAD)), QUAD)
        copy(3 if extra < cheap_restores else pure_source(), 1, PLAIN)
    mul(save, 3)

    for index in range(2, 16):
        other = save if index == 15 else 2
        if index >= 3 and index != 15:
            mul(2, 3 if index < 13 else 4 if index == 13 else late[0])
        second = 3 if index < 13 else 4 if index == 13 else late[index - 13]
        mul(1, second)
        event("add", EXITS[index], ((1, QUAD), (other, QUAD)), QUAD, index)
        if index < 15:
            copy(pure_source(), 1, PLAIN)
    quadratic_sources = [QUAD_SLOTS[next(high)] for _ in range(q4 - 1)]
    for source in quadratic_sources:
        copy(source, 37, QUAD)
    assert next(high, None) is None and not spare_mul_reads

    # Insert quadratic read padding while cells 1 and 2 hold the first unselected pair.
    splice = next(i for i, e in enumerate(events) if e[4] == 2)
    real_q1 = sum(a > 1 and v.quadratic for _, _, src, _, _ in events for a, v in src)
    q1_pad = q1 - real_q1
    assert q1_pad >= cancellations
    padded = [("copy", 37, ((2, QUAD),), QUAD, None)] * (q1_pad - cancellations)
    padded.extend([("add", 37, ((2, QUAD), (2, QUAD)), PLAIN, None)] * (cancellations // 2))
    if cancellations % 2:
        padded.append(("add", 37, ((1, QUAD), (2, QUAD)), PLAIN, None))
    t0_pad = t0 - sum(len(src) for _, _, src, _, _ in events + padded)
    spills = sorted(set(quadratic_sources) - {save})
    assert t0_pad >= len(spills)
    spill_writes = spills + [37] * (t0_pad - len(spills))
    padded.extend(("copy", dst, ((1, QUAD),), QUAD, None) for dst in spill_writes)
    events[splice:splice] = padded
    return events


def essential_products(events, exits):
    """Replay the qLiveExactBefore recurrence from FourUse.lean."""
    live = set(exits)
    essential = set()
    for pc in range(len(events) - 1, -1, -1):
        op, dst, operands, result, _ = events[pc]
        if dst not in live:
            continue
        live.remove(dst)
        if op == "mul":
            if result.quadratic:
                essential.add(pc)
        elif result.quadratic:
            live.update(address for address, value in operands if value.quadratic)
    return essential


def incumbent(path):
    lines = path.read_text().splitlines()
    inputs = list(map(int, lines[0].split(",")))
    exits = list(map(int, lines[-1].split(",")))
    instructions = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *sources = map(int, args.split(","))
        if op != "copy" and len(sources) == 1:
            sources.insert(0, dst)
        instructions.append((op, dst, sources))

    def observe(full):
        left, alternating = full
        projected_left = sum(((left >> a) & 1) << i for i, a in enumerate(PORTS))
        projected_q = sum(((alternating >> (32*a+b)) & 1) << (N*i+j)
                          for i, a in enumerate(PORTS) for j, b in enumerate(PORTS))
        return Value(bool(alternating), projected_left, projected_q)

    memory = {address: (1 << label, 0) for label, address in enumerate(inputs)}
    initial = {a: observe(v) for a, v in memory.items()}
    last = {dst: pc for pc, (_, dst, _) in enumerate(instructions)}
    events = []
    for pc, (op, dst, sources) in enumerate(instructions):
        left = memory[sources[0]]
        operands = tuple((a, observe(memory[a])) for a in sources)
        if op == "copy":
            result = left
        else:
            right = memory[sources[1]]
            if op == "mul":
                assert not (left[1] or right[1])
                result = (0, sum((((left[0] >> a) & (right[0] >> b) & 1)
                                  ^ ((left[0] >> b) & (right[0] >> a) & 1)) << (32*a+b)
                                 for a in range(32) for b in range(32)))
            else:
                assert op in ("add", "sub")
                result = (left[0] ^ right[0], left[1] ^ right[1])
        memory[dst] = result
        final = exits.index(dst) if dst in exits and last[dst] == pc else None
        events.append((op, dst, operands, observe(result), final))
    return events, exits, initial


def replay(events, exits, initial):
    cells = dict(initial)
    locked = {}
    masks = [0]
    counts = Counter()
    essential = essential_products(events, exits)
    for pc, (op, dst, operands, result, final) in enumerate(events):
        seen = {}
        assert dst > 0 and dst not in locked
        for address, value in operands:
            assert address > 0 and seen.setdefault(address, value) == value
            assert value.quadratic or value.alternating == 0
            if address <= TRACKED:
                assert cells.get(address) == value, (pc, address, cells.get(address), value)
            if address in locked:
                assert value == locked[address]
            counts["t0"] += 1
            counts["cost"] += isqrt(address - 1) + 1
            for cap in BOUNDS:
                counts[cap] += address > cap
            if value.quadratic:
                counts["q1"] += address > 1
                counts["q4"] += address > 4
            elif op == "mul":
                counts["m1"] += address > 1
                counts["m4"] += address > 4
            else:
                counts["n0"] += 1
                counts["n1"] += address > 1
                counts["n4"] += address > 4
        assert result.quadratic or result.alternating == 0
        if op == "copy":
            assert len(operands) == 1 and result == operands[0][1]
        elif op in ("add", "sub"):
            (_, u), (_, v) = operands
            assert result.linear == u.linear ^ v.linear
            assert result.alternating == u.alternating ^ v.alternating
            assert not result.quadratic or (len(seen) == 2 and (u.quadratic or v.quadratic))
            if not result.quadratic:
                counts["d"] += sum(a > 1 and value.quadratic for a, value in operands)
        else:
            assert op == "mul"
            (_, u), (_, v) = operands
            assert result.linear == 0 and result.alternating == product(u.linear, v.linear)
            assert not result.quadratic or (len(seen) == 2 and not u.quadratic and not v.quadratic)
            if pc in essential:
                counts["p"] += result.quadratic
        if dst <= TRACKED:
            cells[dst] = result
        if final is not None:
            assert dst == exits[final] and result == (TARGETS[final] if final < 2 else QUAD)
            locked[dst] = result
        masks.append(sum(1 << (address - 1) for address in locked if address <= 4))
    assert set(locked) == set(exits) and len(exits) == 16
    for address in exits:
        counts["cost"] += isqrt(address - 1) + 1
        counts["e4"] += address > 4
        for cap in BOUNDS:
            counts[cap] += address > cap
    return counts, masks


def main():
    rows = [tuple(map(int, line.split())) for line in (HERE / "selected448.txt").read_text().splitlines()]
    assert len(rows) == 21 and len(set(rows)) == len(rows)
    assert all(rank(target.alternating) == 8 for target in TARGETS)
    assert sorted(value.linear for value in INITIAL.values() if value.linear) == [1 << i for i in range(N)]
    records = []
    histories = set()
    for row in rows:
        events = construct(row)
        assert all(address <= TRACKED for _, _, operands, _, _ in events for address, _ in operands)
        counts, masks = replay(events, EXITS, INITIAL)
        observed = tuple(counts[key] for key in ("n0", "n1", "n4", "m4", "q4", "t0", "p", "q1", "e4", *BOUNDS, "d"))
        assert observed == row[1:], (counts, row, observed)
        assert counts["cost"] == 448 and counts["p"] == counts["m1"]
        records.append(dict(row=row, masks=masks, events=events))
        for order in permutations((2, 3, 4)):
            address_map = dict(zip((2, 3, 4), order))

            def rename(address):
                return address_map.get(address, address)

            permuted = [(op, rename(dst), tuple((rename(a), v) for a, v in operands), result, final)
                        for op, dst, operands, result, final in events]
            permuted_counts, permuted_masks = replay(permuted, tuple(map(rename, EXITS)),
                                                    {rename(a): v for a, v in INITIAL.items()})
            assert permuted_counts == counts
            histories.add(tuple(dict.fromkeys(permuted_masks)))
    certificate = dict(ports=PORTS, exits=EXITS, initial=INITIAL, paths=records)
    (HERE / "paths448.json").write_text(json.dumps(certificate, default=vars, separators=(",", ":")) + "\n")
    print(f"{len(records)} ordered paths; each pays 448")
    print("Cheap final occupancy masks, including cheap-address permutations:", sorted(histories))
    counts, masks = replay(*incumbent(HERE.parent / "candidate" / "best_4x4.ir"))
    assert counts["cost"] == 665
    print("Incumbent replay:", counts["cost"], tuple(dict.fromkeys(masks)))


if __name__ == "__main__":
    main()

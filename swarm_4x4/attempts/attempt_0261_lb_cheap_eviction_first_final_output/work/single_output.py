"""Construct and replay ordered 36-cell paths on the screened 448 frontier."""
from collections import Counter
from dataclasses import dataclass
from math import isqrt
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
PORTS = (0, 1, 2, 3, 16, 20, 24, 28)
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
    return sum((((left >> a) & (right >> b) & 1) ^ ((left >> b) & (right >> a) & 1)) << (8*a+b)
               for a in range(8) for b in range(8))


PLAIN = linear(0)
QUAD = Value(True, 0, 0)
TARGET = Value(True, 0, sum(product(1 << k, 1 << (k+4)) for k in range(4)))
TRACKED = 36
# One ordinary linear source, one quadratic source and one reserved spill per band.
PURE_SLOTS = (8, 15, 21, 33)
QUAD_SLOTS = (9, 16, 22, 34)
INITIAL = {1: linear(1), **{a: PLAIN for a in (2, 3, 4, *PURE_SLOTS)}}
INITIAL.update({26 + k: linear(1 << (k + 4)) for k in range(4)})
INITIAL.update({29 + k: linear(1 << k) for k in range(1, 4)})
for address in range(1, 50):
    if len(INITIAL) == 32:
        break
    if address not in QUAD_SLOTS:
        INITIAL.setdefault(address, PLAIN)
assert len(INITIAL) == 32


def rank(tag):
    pivots = {}
    for index in range(8):
        row = (tag >> (8*index)) & 255
        while row:
            pivot = row.bit_length()
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def construct(row):
    _, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, _ = row
    assert e4 == sum(a > 4 for a in EXITS)
    high_all = n4 + m4 + q4
    above9, above16, above25 = (r - sum(a > cap for a in EXITS)
                               for r, cap in zip((r9, r16, r25), BOUNDS))
    # Seven reads fetch the projected units that are initially resident above 25.
    band_counts = (high_all - above9, above9 - above16, above16 - above25, above25 - 7)
    assert min(band_counts) >= 0
    high = iter(band for band, count in enumerate(band_counts) for _ in range(count))

    def pure_source():
        return PURE_SLOTS[next(high)]

    save = QUAD_SLOTS[next(high)]
    selected = list(range(26, 30))
    late = [pure_source() for _ in range(3)]
    spare_mul_reads = [pure_source() for _ in range(m4 - len(selected) - len(late))]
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

    accumulated = 0
    for k, source in enumerate(selected):
        left, right = linear(1 << k), linear(1 << (k + 4))
        mul(2 if k == 0 else 1, source, left, right)
        term = product(left.linear, right.linear)
        if k:
            dst = EXITS[0] if k == 3 else 2
            event("add", dst, ((1, Value(True, 0, term)), (2, Value(True, 0, accumulated))),
                  Value(True, 0, accumulated ^ term), 0 if k == 3 else None)
        accumulated ^= term
        copy(30 + k, 1, linear(1 << (k + 1))) if k < 3 else copy(pure_source(), 1, PLAIN)

    # The three nonzero reloads have dedicated addresses and are counted in n4.
    extras = p - 34
    cheap_restores = min(extras, n1 - n4)
    high_restores = extras - cheap_restores
    restores = 4 + 14 + high_restores
    for addr, count in ((1, n0 - n1), (3, n1 - n4 - cheap_restores), (None, n4 - restores)):
        assert count >= 0
        for _ in range(count):
            copy(pure_source() if addr is None else addr, 37, PLAIN)

    # Absorb spare products in the running sum of output 1.
    mul(2, 3)
    for extra in range(extras):
        mul(1, 3)
        event("add", 2, ((1, QUAD), (2, QUAD)), QUAD)
        copy(3 if extra < cheap_restores else pure_source(), 1, PLAIN)
    mul(save, 3)

    for index in range(1, 16):
        other = save if index == 15 else 2
        if index >= 2 and index != 15:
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
    splice = next(i for i, e in enumerate(events) if e[4] == 1)
    real_q1 = sum(a > 1 and v.quadratic for _, _, src, _, _ in events for a, v in src)
    q1_pad = q1 - real_q1
    assert q1_pad >= 0
    events[splice:splice] = [("copy", 37, ((2, QUAD),), QUAD, None)] * q1_pad
    t0_pad = t0 - sum(len(src) for _, _, src, _, _ in events)
    spills = sorted(set(quadratic_sources) - {save})
    assert t0_pad >= len(spills)
    spill_writes = spills + [37] * (t0_pad - len(spills))
    events[splice:splice] = [("copy", dst, ((1, QUAD),), QUAD, None) for dst in spill_writes]
    return events


def replay(events, exits, initial, essential=None):
    cells = dict(initial)
    locked = {}
    masks = [0]
    counts = Counter()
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
            assert not result.quadratic or u.quadratic or v.quadratic
        else:
            assert op == "mul"
            (_, u), (_, v) = operands
            assert result.linear == 0 and result.alternating == product(u.linear, v.linear)
            assert not result.quadratic or (len(seen) == 2 and not u.quadratic and not v.quadratic)
            if essential is None or pc in essential:
                counts["p"] += result.quadratic
        if dst <= TRACKED:
            cells[dst] = result
        if final is not None:
            assert dst == exits[final] and result == (TARGET if final == 0 else QUAD)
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
    assert rank(TARGET.alternating) == 8
    records = []
    for row in rows:
        events = construct(row)
        counts, masks = replay(events, EXITS, INITIAL)
        observed = tuple(counts[key] for key in ("n0", "n1", "n4", "m4", "q4", "t0", "p", "q1", "e4", *BOUNDS))
        assert observed == row[1:-1], (counts, row, observed)
        assert counts["cost"] == 448 and counts["p"] == counts["m1"]
        records.append(dict(row=row, masks=masks, events=events))
    (HERE / "single_paths448.json").write_text(json.dumps(records, default=vars, separators=(",", ":")) + "\n")
    print(f"{len(records)} ordered paths; each pays 448")
    print("Cheap final occupancy masks:", sorted({tuple(dict.fromkeys(r["masks"])) for r in records}))


if __name__ == "__main__":
    main()

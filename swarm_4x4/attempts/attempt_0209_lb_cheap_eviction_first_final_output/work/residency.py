"""Construct tagged residency paths and independently replay their counters."""
import json
from math import isqrt
from collections import Counter
from pathlib import Path

HERE = Path(__file__).parent
LINEAR = (False, 0)
THRESHOLDS = (9, 16, 25)


def output_pieces(index):
    i, j = divmod(index, 4)
    return tuple(sum(1 << (16 * (4 * i + k) + 4 * k + j) for k in pair)
                 for pair in ((0, 1), (2, 3)))


def rank(tag):
    basis = {}
    for i in range(16):
        row = (tag >> (16 * i)) & 65535
        while row:
            pivot = row.bit_length()
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def witness(row):
    _, n0, n1, n4, m4, q4, t0, products, q1, e4, r9, r16, r25, _ = row
    final_destinations = [5, 6, 7, 10, 11, 12, 13, 14, 17, 18, 19, 20, 3, 4, 2, 1]
    assert e4 == sum(a > 4 for a in final_destinations)
    high_count = n4 + m4 + q4
    above9 = r9 - sum(a > 9 for a in final_destinations)
    above16 = r16 - sum(a > 16 for a in final_destinations)
    above25 = r25 - sum(a > 25 for a in final_destinations)
    high = iter([8] * (high_count - above9) + [15] * (above9 - above16)
                + [21] * (above16 - above25) + list(range(26, 26 + above25)))
    events = []
    late_sources = iter([next(high) for _ in range(3)])
    last_q = next(high)

    def copy(src, dst, value):
        events.append(("copy", ((src, value),), dst, value, None))

    remaining_high_mul = m4 - 3

    def mul(dst, tag, cheap_second=None):
        nonlocal remaining_high_mul
        if cheap_second is None:
            second = next(late_sources)
        elif remaining_high_mul:
            second = next(high)
            remaining_high_mul -= 1
        else:
            second = cheap_second
        events.append(("mul", ((1, LINEAR), (second, LINEAR)), dst, (True, tag), None))

    restores = 16
    assert n4 >= restores and m4 >= 3
    for address, count in ((1, n0 - n1), (3, n1 - n4), (0, n4 - restores)):
        for _ in range(count):
            copy(address or next(high), 36, LINEAR)

    for index in range(products - 32):
        dst = 1 if index == products - 33 else 2
        mul(dst, 1, 3)
    padding = t0 - n0 - 2 * products - q1 - 16
    assert padding >= 0 and q4 >= 1
    for _ in range(padding):
        copy(1, 36, (True, 1))
    for _ in range(q4 - 1):
        copy(next(high), 36, (True, 1))
    copy(next(high), 1, LINEAR)

    mul(last_q, output_pieces(15)[1], 3)
    for index, dst in enumerate(final_destinations):
        first, second = output_pieces(index)
        other = last_q if index == 15 else 2
        cheap_second = 3 if index < 13 else 4 if index == 13 else None
        if index != 15:
            mul(other, second, cheap_second)
        mul(1, first, cheap_second)
        if index == 0:
            padding = q1 - (q4 - 1) - 16
            assert padding >= 0
            for _ in range(padding):
                copy(2, 36, (True, second))
        events.append(("add", ((1, (True, first)), (other, (True, second))),
                       dst, (True, first ^ second), index))
        if index < 15:
            copy(next(high), 1, LINEAR)
    assert next(high, None) is None and next(late_sources, None) is None
    assert remaining_high_mul == 0
    return events, final_destinations


def replay(events, exits, homes=range(1, 5)):
    cells = {a: LINEAR if a in homes else None for a in range(1, 5)}
    locked = {}
    occupation = [0]
    counts = Counter()
    for opcode, operands, dst, result, final in events:
        read_values = {}
        for address, value in operands:
            assert read_values.setdefault(address, value) == value
            counts["cost"] += isqrt(address - 1) + 1
            if address in cells:
                assert cells[address] == value, (address, cells[address], value)
            if address in locked:
                assert value == locked[address]
            quadratic, tag = value
            assert quadratic or not tag
            counts["t0"] += 1
            for threshold in THRESHOLDS:
                counts[threshold] += address > threshold
            if quadratic:
                counts["q1"] += address > 1
                counts["q4"] += address > 4
            elif opcode == "mul":
                counts["m4"] += address > 4
                counts["m1"] += address > 1
            else:
                counts["n0"] += 1
                counts["n1"] += address > 1
                counts["n4"] += address > 4
        assert dst not in locked and dst >= 1
        assert result[0] or not result[1]
        if opcode == "copy":
            assert len(operands) == 1 and result == operands[0][1]
        elif opcode in ("add", "sub"):
            assert len(operands) == 2
            (_, (lq, left)), (_, (rq, right)) = operands
            assert result[1] == left ^ right and (not result[0] or lq or rq)
        else:
            assert opcode == "mul" and len(operands) == 2
            assert rank(result[1]) <= 2
            assert not result[0] or (len(read_values) == 2 and
                                     all(not value[0] for _, value in operands))
            counts["products"] += result[0]
        if dst in cells:
            cells[dst] = result
        if final is not None:
            first, second = output_pieces(final)
            assert result == (True, first ^ second) and dst == exits[final]
            locked[dst] = result
        occupation.append(sum(1 << (address - 1) for address in locked if address <= 4))
    assert set(locked) == set(exits) and len(exits) == 16
    for address in exits:
        counts["cost"] += isqrt(address - 1) + 1
        counts["e4"] += address > 4
        for threshold in THRESHOLDS:
            counts[threshold] += address > threshold
    return counts, occupation


def incumbent_events(path):
    lines = path.read_text().splitlines()
    homes = [int(a) for a in lines[0].split(",")]
    exits = [int(a) for a in lines[-1].split(",")]
    ops = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *sources = map(int, args.split(","))
        if op != "copy" and len(sources) == 1:
            sources.insert(0, dst)
        ops.append((op, dst, sources))
    last = {dst: i for i, (_, dst, _) in enumerate(ops)}
    memory = {a: (1 << i, 0) for i, a in enumerate(homes)}

    def observe(value):
        full = value[1]
        mixed = 0
        for a in range(16):
            mixed |= ((full >> (32 * a + 16)) & 65535) << (16 * a)
        return bool(full), mixed

    events = []
    for i, (op, dst, sources) in enumerate(ops):
        operands = tuple((a, observe(memory[a])) for a in sources)
        if op == "mul":
            (left, _), (right, _) = (memory[a] for a in sources)
            wedge = 0
            for a in range(32):
                for b in range(a + 1, 32):
                    coefficient = ((left >> a) & (right >> b)) ^ ((left >> b) & (right >> a))
                    wedge |= (coefficient & 1) << (32 * a + b)
            result = (0, wedge)
        elif op == "copy":
            result = memory[sources[0]]
        else:
            (left, qleft), (right, qright) = (memory[a] for a in sources)
            result = (left ^ right, qleft ^ qright)
        memory[dst] = result
        final = exits.index(dst) if dst in exits and last[dst] == i else None
        events.append((op, operands, dst, observe(result), final))
    return events, exits, homes


def main():
    results = []
    for line in (HERE / "rows447.txt").read_text().splitlines():
        row = tuple(map(int, line.split()))
        events, exits = witness(row)
        counts, masks = replay(events, exits)
        projection = tuple(counts[key] for key in
                           ("n0", "n1", "n4", "m4", "q4", "t0", "products", "q1", "e4", *THRESHOLDS))
        assert projection == row[1:-1], (counts, row)
        assert counts["m1"] == counts["products"] and counts["cost"] == 447
        results.append(dict(row=row, events=events, exits=exits, masks=masks, cost=counts["cost"]))
    (HERE / "paths447.json").write_text(json.dumps(results, separators=(",", ":")) + "\n")
    visible = {tuple(map(int, line.split()))
               for line in (HERE / "rows447_visibility.txt").read_text().splitlines()}
    assert visible <= {record["row"] for record in results}
    print(f"{len(results)} reachable rows, including all {len(visible)} visibility rows")
    print("Distinct mask histories:", sorted({tuple(dict.fromkeys(r["masks"])) for r in results}))
    incumbent = HERE.parent / "candidate" / "best_4x4.ir"
    counts, masks = replay(*incumbent_events(incumbent))
    assert counts["cost"] == 665
    print("Incumbent replay:", counts["cost"], tuple(dict.fromkeys(masks)))



if __name__ == "__main__":
    main()

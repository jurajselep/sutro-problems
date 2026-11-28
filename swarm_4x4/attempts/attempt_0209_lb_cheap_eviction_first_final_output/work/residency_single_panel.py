"""Construct tagged residency paths and independently replay their counters."""
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).parent
LINEAR = (False, 0)
THRESHOLDS = (9, 16, 25)


def witness(row):
    _, n0, n1, n4, m4, q4, t0, products, q1, e4, r9, r16, r25, _ = row
    exits = list(range(1, 17))
    assert e4 == 12
    high_count = n4 + m4 + q4
    above9 = r9 - sum(a > 9 for a in exits)
    above16 = r16 - sum(a > 16 for a in exits)
    above25 = r25 - sum(a > 25 for a in exits)
    high = iter([5] * (high_count - above9) + [10] * (above9 - above16)
                + [17] * (above16 - above25) + [26] * above25)
    events = []
    late_sources = [next(high) for _ in range(4)]

    def copy(src, dst, value, final=None):
        events.append(("copy", ((src, value),), dst, value, final))

    def mul(left, right, dst, tag):
        events.append(("mul", ((left, LINEAR), (right, LINEAR)), dst, (True, tag), None))

    for address, count in ((1, n0 - n1), (3, n1 - n4), (0, n4)):
        for _ in range(count):
            copy(address or next(high), 27, LINEAR)
    for index in range(products - 16):
        sources = (next(high) if 2 * index < m4 - 4 else 3,
                   next(high) if 2 * index + 1 < m4 - 4 else 4)
        mul(*sources, 1, 1)
    assert m4 <= 2 * (products - 16)

    # Quadratic padding is an ordinary read and overwrite, before any final locks.
    for _ in range(t0 - n0 - 2 * products - q1 - 1):
        copy(1, 27, (True, 1))
    for _ in range(q4):
        copy(next(high), 27, (True, 1))
    assert next(high, None) is None

    final_destinations = [*range(5, 17), 1, 3, 4, 2]
    for index, dst in enumerate(final_destinations):
        value = (True, 1 << index)
        if index < 14:
            left, right = 3, 4
        else:
            offset = 2 * (index - 14)
            left, right = late_sources[offset:offset + 2]
        mul(left, right, 2, value[1])
        if index == 0:
            for _ in range(q1 - q4 - 16 - 15):
                copy(2, 27, value)
        copy(2, dst, value, index)
    return events, final_destinations


def replay(events, exits):
    cells = dict.fromkeys(range(1, 5), LINEAR)
    locked = set()
    occupation = [0]
    counts = Counter()
    for opcode, operands, dst, result, final in events:
        for address, value in operands:
            if address in cells:
                assert cells[address] == value, (address, cells[address], value)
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
            else:
                counts["n0"] += 1
                counts["n1"] += address > 1
                counts["n4"] += address > 4
        assert dst not in locked
        if opcode == "copy":
            assert len(operands) == 1 and result == operands[0][1]
        else:
            assert opcode == "mul" and len(operands) == 2
            assert all(not value[0] for _, value in operands)
            counts["products"] += result[0]
        if dst in cells:
            cells[dst] = result
        if final is not None:
            assert result == (True, 1 << final) and dst == exits[final]
            locked.add(dst)
        occupation.append(sum(1 << (address - 1) for address in locked if address <= 4))
    assert locked == set(exits) and len(exits) == 16
    for address in exits:
        counts["t0"] += 1
        counts["q1"] += address > 1
        counts["e4"] += address > 4
        for threshold in THRESHOLDS:
            counts[threshold] += address > threshold
    return tuple(counts[key] for key in
                 ("n0", "n1", "n4", "m4", "q4", "t0", "products", "q1", "e4", *THRESHOLDS)), occupation


def main():
    results = []
    for line in (HERE / "rows447.txt").read_text().splitlines():
        row = tuple(map(int, line.split()))
        events, exits = witness(row)
        counts, masks = replay(events, exits)
        assert counts == row[1:-1], (counts, row)
        results.append(dict(row=row, events=events, exits=exits, masks=masks))
    (HERE / "paths447.json").write_text(json.dumps(results, separators=(",", ":")) + "\n")
    print(f"{len(results)} reachable rows")


if __name__ == "__main__":
    main()

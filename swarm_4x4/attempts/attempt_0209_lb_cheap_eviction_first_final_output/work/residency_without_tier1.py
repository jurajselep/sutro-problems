"""Construct tagged residency paths and independently replay their counters."""
import json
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
                + [21] * (above16 - above25) + [26] * above25)
    events = []
    late_sources = iter([next(high) for _ in range(8)])
    last_q = next(high)

    def copy(src, dst, value):
        events.append(("copy", ((src, value),), dst, value, None))

    def mul(left, right, dst, tag):
        if left == right:
            assert left in (8, 15, 21, 26)
            right += 1
        events.append(("mul", ((left, LINEAR), (right, LINEAR)), dst, (True, tag), None))

    for address, count in ((1, n0 - n1), (3, n1 - n4), (0, n4)):
        for _ in range(count):
            copy(address or next(high), 30, LINEAR)
    assert 0 <= m4 - 8 <= 2 * (products - 32)
    for index in range(products - 32):
        sources = (next(high) if 2 * index < m4 - 8 else 3,
                   next(high) if 2 * index + 1 < m4 - 8 else 4)
        mul(*sources, 1, 1)

    padding = t0 - n0 - 2 * products - q1 - 1 - 16
    assert padding >= 0 and q4 >= 1
    for _ in range(padding):
        copy(1, 30, (True, 1))
    for _ in range(q4 - 1):
        copy(next(high), 30, (True, 1))
    assert next(high, None) is None

    mul(3, 4, last_q, output_pieces(15)[1])
    for index, dst in enumerate(final_destinations):
        first, second = output_pieces(index)
        other = last_q if index == 15 else 2
        pieces = [(1, first)] if index == 15 else [(1, first), (other, second)]
        for slot, tag in pieces:
            if index < 13:
                left, right = 3, 4
            elif index == 13:
                left, right = 4, next(late_sources)
            else:
                left, right = next(late_sources), next(late_sources)
            mul(left, right, slot, tag)
        if index == 0:
            padding = q1 - (q4 - 1) - 16 - 15
            assert padding >= 0
            for _ in range(padding):
                copy(2, 30, (True, second))
        events.append(("add", ((1, (True, first)), (other, (True, second))),
                       dst, (True, first ^ second), index))
    assert next(late_sources, None) is None
    return events, final_destinations


def replay(events, exits):
    cells = dict.fromkeys(range(1, 5), LINEAR)
    locked = {}
    occupation = [0]
    counts = Counter()
    for opcode, operands, dst, result, final in events:
        for address, value in operands:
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
            else:
                counts["n0"] += 1
                counts["n1"] += address > 1
                counts["n4"] += address > 4
        assert dst not in locked
        if opcode == "copy":
            assert len(operands) == 1 and result == operands[0][1]
        elif opcode in ("add", "sub"):
            assert len(operands) == 2
            (_, (lq, left)), (_, (rq, right)) = operands
            assert result[1] == left ^ right and (not result[0] or lq or rq)
        else:
            assert opcode == "mul" and len(operands) == 2
            assert rank(result[1]) <= 2
            assert all(not value[0] for _, value in operands)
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
    visible = {tuple(map(int, line.split()))
               for line in (HERE / "rows447_visibility.txt").read_text().splitlines()}
    assert visible <= {record["row"] for record in results}
    print(f"{len(results)} reachable rows, including all {len(visible)} visibility rows")
    print("Distinct mask histories:", sorted({tuple(dict.fromkeys(r["masks"])) for r in results}))



if __name__ == "__main__":
    main()

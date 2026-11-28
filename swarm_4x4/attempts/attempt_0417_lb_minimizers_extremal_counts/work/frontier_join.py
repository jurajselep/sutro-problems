"""Exact integer Walsh spectrum and read-budget projection at cap 448."""
from collections import Counter
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ATTEMPTS = HERE.parents[1]


def rank(mask):
    pivots = {}
    for i in range(4):
        row = (mask >> (4 * i)) & 15
        while row:
            pivot = row.bit_length()
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def verify(tags):
    weights = [0] * (1 << 16)
    for tag in tags:
        weights[tag] += 1
    stride = 1
    while stride < len(weights):
        for block in range(0, len(weights), 2 * stride):
            for i in range(block, block + stride):
                a, b = weights[i], weights[i + stride]
                weights[i], weights[i + stride] = a + b, a - b
        stride *= 2
    assert all((len(tags)-weight)//2 >= 4*rank(mask)
               for mask, weight in enumerate(weights))


def main():
    # Attempt 39's affine evaluations on the four columns. Adjacent tag
    # slots label physical product positions, but carry no operand assignment.
    base = [sum(bit << (4 * i + column) for i, bit in enumerate((1, x, y, z)))
            for column in range(4) for x, y, z in product(range(2), repeat=3)]
    rows = [tuple(map(int, s.split())) for s in (HERE / "rows448.txt").read_text().splitlines()]
    source = next(ATTEMPTS.glob("attempt_0237_*/work/frontier448.txt"))
    archived = [tuple(map(int, line.split("|")[1].split()))
                for line in source.read_text().splitlines()]
    assert set(archived) <= set(rows)
    for count in sorted({row[7] for row in rows}):
        assert count >= len(base)
        verify(base + base[:count-len(base)])
    for label, cases in (("raw", rows), ("archived", archived)):
        for pairs in (0, 1, 2):
            # Existential prefix-above-25 budget can be zero in this projection.
            survivors = [row for row in cases if 35+pairs <= 25+row[12]]
            print(label, "min pairs", pairs, len(survivors), "/", len(cases),
                  "product counts", dict(sorted(Counter(r[7] for r in survivors).items())))
        print(label, "R25", Counter(row[12] for row in cases))


if __name__ == "__main__":
    main()

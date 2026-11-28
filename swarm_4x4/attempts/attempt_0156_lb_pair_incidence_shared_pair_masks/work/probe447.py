#!/usr/bin/env python3
"""Check the spectral target and the cost-447 cover with 36 products."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]


def mul(a, b):
    value = 0
    for _ in range(4):
        if b & 1:
            value ^= a
        b >>= 1
        a = ((a << 1) & 15) ^ (3 if a & 8 else 0)
    return value


def rank(matrix):
    rows = [row[:] for row in matrix]
    used = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(used, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[used], rows[pivot] = rows[pivot], rows[used]
        inverse = next(i for i in range(1, 16) if mul(i, rows[used][col]) == 1)
        rows[used] = [mul(inverse, x) for x in rows[used]]
        for i in range(used + 1, len(rows)):
            factor = rows[i][col]
            rows[i] = [a ^ mul(factor, b) for a, b in zip(rows[i], rows[used])]
        used += 1
    return used


def main():
    left, right = (9, 4, 2, 1), (1, 2, 4, 8)
    target = [[0] * 32 for _ in range(32)]
    for i in range(4):
        for j in range(4):
            for k in range(4):
                a, b = 4 * i + k, 16 + 4 * k + j
                target[a][b] = target[b][a] = mul(left[i], right[j])
    assert rank(target) == 8
    print("GF(16) spectral target rank: 8")

    binary = subprocess.check_output(
        [ROOT / "scripts/extremal-scan", "--print-binary", "joint-reserve"],
        text=True).strip()
    rows = subprocess.check_output(
        [binary, "joint-reserve", "cases", "447", "--frequent-surplus"],
        text=True).splitlines()
    survivors = 0
    for row in rows:
        c, n0, n1, _, m4, _, _, products, _, _, r9, _, _, d = map(int, row.split())
        if (c, products) != (0, 36):
            continue
        lower = 122 - 2 * products  # frequent-surplus floor for c=0, 4P<152
        upper = min((n0 + m4 + 36 + 2*d) // 2, 4 + m4 + n1 + d, r9 + c + n1 + d - 22)
        assert (lower, upper) == (50, 50)
        survivors += 1
    assert (len(rows), survivors) == (32, 10)
    print(f"{survivors}/{len(rows)} rows force (P,D)=(36,50)")
    print("The transfer requires weighted defect >= 6 + 2 * inactive projection defect.")


if __name__ == "__main__":
    main()

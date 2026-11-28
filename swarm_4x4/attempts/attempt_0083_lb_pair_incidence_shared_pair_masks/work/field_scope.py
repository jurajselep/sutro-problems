"""Measure the field-specialization condition omitted by the binary projection."""
from weighted_probe import witness


def mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 16:
            a ^= 19  # X^4 + X + 1
        b >>= 1
    return result


def rank(rows):
    pivots = {}
    for row in rows:
        for i, a in enumerate(row):
            if not a:
                continue
            if i in pivots:
                row = [x ^ mul(a, y) for x, y in zip(row, pivots[i])]
            else:
                inv = next(b for b in range(1, 16) if mul(a, b) == 1)
                pivots[i] = [mul(inv, x) for x in row]
                break
    return len(pivots)


def weighted_rank(directions, edges):
    matrix = [[0 for _ in range(32)] for _ in range(32)]
    for u, v, tag in edges:
        weight = 0
        for i, coefficient in enumerate((9, 4, 2, 1)):
            if tag >> i & 1:
                weight ^= coefficient
        x, y = directions[u], directions[v]
        for i, row in enumerate(matrix):
            for j in range(32):
                if (((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1:
                    row[j] ^= weight
    return rank(matrix)


if __name__ == "__main__":
    for products in (36, 37, 38):
        print(f"P={products}: specialization rank {weighted_rank(*witness(40-products))}")

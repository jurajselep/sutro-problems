"""Exact witness for the pair-mask relaxation of the cached 425 bound."""
from itertools import combinations


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def parity(x):
    return x.bit_count() % 2


def find_spread():
    planes = sorted({tuple(sorted((a, b, a ^ b)))
                     for a, b in combinations(range(1, 16), 2)})
    return next(spread for spread in combinations(planes, 5)
                if len(set().union(*map(set, spread))) == 15)


def alternating(rows, directions, f):
    matrix = [0] * max(directions).bit_length()
    for left, right, tag in rows:
        if not parity(f & tag):
            continue
        u, v = directions[left], directions[right]
        for i in range(len(matrix)):
            matrix[i] ^= (v if (u >> i) & 1 else 0) ^ (u if (v >> i) & 1 else 0)
    return matrix


def main():
    spread = find_spread()
    rows = []
    for i, (a, b, ab) in enumerate(spread):
        for block in range(2):
            start = 8 * i + 4 * block
            for j, tag in enumerate((a, b, ab, b)):
                rows.append((start + j, start + (j + 1) % 4, tag))
    directions = [1 << i for i in range(32)]
    directions += [sum(1 << (i + 8 * j) for j in range(4)) for i in range(8)]
    assert len(set(directions)) == 40
    assert len({frozenset((u, v)) for u, v, _ in rows}) == len(rows) == 40
    for f in range(1, 16):
        active = {k for u, v, tag in rows if parity(f & tag) for k in (u, v)}
        assert len(active) == rank(directions[k] for k in active) == 32
        assert rank(alternating(rows, directions, f)) == 32
    c, p, n0, n1, n4, m4, q4, t0 = 0, len(rows), 32, 31, 28, 4, 2, 184
    assert 32 <= c + n0 and 31 <= c + n1 and 28 <= c + n4
    assert 95 <= 3 * n4 + m4 + 4 * q4
    assert n0 + 2 * p + 64 <= t0 and n0 + 3 * p + 32 <= t0
    assert 536 + 5 * c <= 2 * t0 + 2 * m4 + 4 * p
    assert 2 * (p + 32) + 2 * len(directions) <= t0 + m4 + 32 + 4
    score = t0 + n1 + p + 32 + n4 + m4 + q4 + 104
    assert score == 425
    print('Spread:', spread)
    print('Ranks:', [rank(alternating(rows, directions, f)) for f in range(1, 16)])
    print('Attained relaxation minimum:', score)


if __name__ == '__main__':
    main()

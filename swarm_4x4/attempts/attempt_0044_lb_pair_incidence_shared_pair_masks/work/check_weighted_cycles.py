"""Reclassify the native scanner's cycle output by its specialized GF(16) rank."""
from collections import Counter
from pathlib import Path


def product(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return result


def weight(tag):
    result = 0
    for bit, coefficient in enumerate((9, 4, 2, 1)):
        if tag & (1 << bit):
            result ^= coefficient
    return result


def adjacency_rank(weights):
    matrix = [[0] * 4 for _ in range(4)]
    for i, value in enumerate(weights):
        j = (i + 1) % 4
        matrix[i][j] = matrix[j][i] = value

    rank = 0
    for column in range(4):
        pivot = next((i for i in range(rank, 4) if matrix[i][column]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        for i in range(rank + 1, 4):
            # Scaling by a nonzero pivot preserves rank and avoids inversion.
            factor = matrix[i][column]
            leading = matrix[rank][column]
            matrix[i] = [
                product(leading, x) ^ product(factor, y)
                for x, y in zip(matrix[i], matrix[rank])
            ]
        rank += 1
    return rank


lines = Path(__file__).with_name("cycles.txt").read_text().splitlines()
ranks = Counter()
inactive_bad = Counter()
for line in lines:
    tags = tuple(map(int, line.split()))
    a, b, c, d = map(weight, tags)
    rank = adjacency_rank((a, b, c, d))
    assert rank == (4 if product(a, c) ^ product(b, d) else 2)
    ranks[rank] += 1
    inactive = [f for f in range(1, 16) if all((f & t).bit_count() % 2 == 0 for t in tags)]
    assert len(inactive) == 3
    if rank == 2:
        inactive_bad.update(inactive)
assert sum(ranks.values()) == 420
assert sum(inactive_bad.values()) == 3 * ranks[2]
print("rank distribution:", dict(sorted(ranks.items())))
print("rank-two cycle counts inactive by character:", [inactive_bad[f] for f in range(1, 16)])

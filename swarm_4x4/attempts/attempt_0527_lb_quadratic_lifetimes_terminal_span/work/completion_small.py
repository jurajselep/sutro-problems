"""Exhaust all alternating six-dimensional completions over GF(2)."""
from itertools import combinations

from unopened_completion import bits, rank


def verify(size=6):
    edges = list(combinations(range(size), 2))
    minima = [dict() for _ in range(size + 1)]
    for mask in range(1 << len(edges)):
        rows = [0] * size
        for edge in bits(mask):
            i, j = edges[edge]
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
        actual = rank(rows)
        for k, group in enumerate(minima):
            key = tuple(rows[:k])
            group[key] = min(actual, group.get(key, size))
    for k, group in enumerate(minima):
        internal_mask = (1 << k) - 1
        for rows, minimum in group.items():
            predicted = 2 * rank(rows) - rank(row & internal_mask for row in rows)
            assert predicted == minimum
    print(f"Verified {1 << len(edges)} alternating matrices and "
          f"{sum(map(len, minima))} prescribed-row systems at size {size}.")


if __name__ == "__main__":
    verify()

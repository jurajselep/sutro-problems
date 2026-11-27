"""Enumerate all possible tier-four counts with objective at most 101."""
from functools import cache

DIM = [0, 8, 12, 16, 16, 20, 20, 24, 24, 24, 28, 28, 28, 32, 32, 32, 32]


@cache
def required(k, q):
    first = max(0, DIM[k] - 4)
    second = min(max(0, DIM[max(0, 16-k-e)] + e - 4 - q) for e in range(5+q))
    return first + second + 56


def enumerate_counts(limit=101):
    solutions = []
    # Each variable has a positive coefficient in the objective.
    for n in range(limit // 2 + 1):
        for m in range(limit + 1):
            if 4*n+m < 112:
                continue
            for q in range(limit + 1):
                obj = 2*n + max(44, n + m + q + 12)
                if obj > limit:
                    break
                if all(3*n+m >= required(k,q) for k in range(17)):
                    solutions.append((obj, n, m, q))
    return sorted(solutions)


if __name__ == '__main__':
    print('objective, nonmul, mul, nonzero')
    print(enumerate_counts())

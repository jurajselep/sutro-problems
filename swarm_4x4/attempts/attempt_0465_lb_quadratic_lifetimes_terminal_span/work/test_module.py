"""Check elementary-divisor elimination against explicit subgroup enumeration."""
from itertools import product
from random import Random

from torsion_cut import log_order, module_floor


def span(rows, dimension):
    subgroup = {(0,) * dimension}
    for row in rows:
        subgroup = {tuple((a + k * b) % 4 for a, b in zip(v, row))
                    for v in subgroup for k in range(4)}
    return subgroup


def sparse(rows):
    return [{(i, i): value for i, value in enumerate(row) if value} for row in rows]


def check(free, demand, dimension):
    full = span(free + demand, dimension)
    doubles = [tuple(2 * v for v in row) for row in demand]
    half = span(free + doubles, dimension)
    assert (1 << log_order(sparse(free + demand))) == len(full)
    assert len(half) << module_floor(sparse(free), sparse(demand)) == len(full)


pairs = tuple(product(range(4), repeat=2))
for a, b, d in product(pairs, repeat=3):
    check([a, b], [d], 2)

rng = Random(465)
for _ in range(512):
    rows = [tuple(rng.randrange(-8, 9) for _ in range(4)) for _ in range(6)]
    check(rows[:3], rows[3:], 4)
print("Explicit subgroup enumeration agrees on 4096 small and 512 signed cases.")

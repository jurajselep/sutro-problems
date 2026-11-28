"""Exact cap-438 witness for all nonnegative combinations of binary character ranks."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from random import Random

SPREAD = ((1, 2, 3), (4, 8, 12), (5, 10, 15), (6, 11, 13), (7, 9, 14))


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            pivot = v.bit_length()
            if pivot not in pivots:
                pivots[pivot] = v
                break
            v ^= pivots[pivot]
    return len(pivots)


def witness(replacements=2):
    directions, edges = [], []
    for group, (a, b, ab) in enumerate(SPREAD):
        for block in range(2):
            shift = 4 * block

            def embed(v):
                if group < 4:
                    return v << (8 * group + shift)
                return sum(v << (8 * i + shift) for i in range(4))

            start = len(directions)
            directions.extend(embed(1 << i) for i in range(4))
            if group < replacements and block == 0:
                directions.extend(map(embed, (5, 10)))
                edges.extend((start + i, start + i + 1, tag)
                             for i, tag in zip((0, 2, 4), (a, b, ab)))
            else:
                edges.extend((start + i, start + (i + 1) % 4, tag)
                             for i, tag in enumerate((a, b, ab, b)))
    return directions, edges


def profile(directions, edges):
    results = []
    for f in range(1, 16):
        active_edges = [(u, v) for u, v, tag in edges if (f & tag).bit_count() % 2]
        active = {k for edge in active_edges for k in edge}
        matrix = [0] * 32
        for u, v in active_edges:
            x, y = directions[u], directions[v]
            for i in range(32):
                matrix[i] ^= (y if x >> i & 1 else 0) ^ (x if y >> i & 1 else 0)
        results.append((len(active_edges), len(active), rank(directions[k] for k in active),
                        rank(matrix)))
    return results


def check_weights(profile_rows):
    rng = Random(83)
    min_slack = None
    for _ in range(1000):
        weights = [Fraction(rng.randrange(100), rng.randrange(1, 50)) for _ in profile_rows]
        scale = lcm(*(w.denominator for w in weights))
        integer = [int(scale * w) for w in weights]
        assert len(set(weights)) > 1
        assert all(i >= 0 and i == scale * w for i, w in zip(integer, weights))
        for column in (1, 2, 3):
            slack = sum(i * (row[column] - 32) for i, row in zip(integer, profile_rows))
            assert slack >= 0
            min_slack = slack if min_slack is None else min(min_slack, slack)
    print("1000 nonuniform rational vectors, minimum integer slack:", min_slack)


if __name__ == "__main__":
    assert sorted(sum(SPREAD, ())) == list(range(1, 16))
    assert all(a ^ b == ab for a, b, ab in SPREAD)
    directions, edges = witness()
    assert len(set(directions)) == len(directions) == 44
    assert len({tuple(sorted((u, v))) for u, v, _ in edges}) == len(edges) == 38
    rows = profile(directions, edges)
    assert all(min(row[1:]) == 32 for row in rows)
    check_weights(rows)
    print("Directions:", directions)
    print("Tagged edges:", edges)
    print("Profiles (active edges, active directions, direction rank, alternating rank):", rows)

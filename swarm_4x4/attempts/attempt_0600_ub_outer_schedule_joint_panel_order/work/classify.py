"""Enumerate signed unit-coefficient, minimally dense, all-mixed 3×3 bases."""
from itertools import permutations, product
import json


def inverse(matrix):
    a, b, c, d, e, f, g, h, i = matrix
    adj = (e*i-f*h, c*h-b*i, b*f-c*e,
           f*g-d*i, a*i-c*g, c*d-a*f,
           d*h-e*g, b*g-a*h, a*e-b*d)
    determinant = a*adj[0] + b*adj[3] + c*adj[6]
    if abs(determinant) == 1:
        return tuple(determinant*x for x in adj)


def all_mixed(matrix, axis):
    counts = [sum(matrix[x] != 0 for x in group) for group in axis]
    return sorted(counts) == [2, 2, 3]


def orbit(matrix):
    indices = list(permutations(range(3)))
    signs = list(product((-1, 1), repeat=3))
    return {
        tuple(row_sign[r]*col_sign[c]*matrix[3*rp[r]+cp[c]]
              for r in range(3) for c in range(3))
        for rp, cp, row_sign, col_sign in product(indices, indices, signs, signs)
    }


def main():
    rows = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
    cols = [(0, 3, 6), (1, 4, 7), (2, 5, 8)]
    candidates = set()
    matching = 0
    for matrix in product((-1, 0, 1), repeat=9):
        if not all_mixed(matrix, rows):
            continue
        dual = inverse(matrix)
        if dual is None or any(abs(x) > 1 for x in dual) or not all_mixed(dual, cols):
            continue
        candidates.add(matrix)
        if any(all(matrix[3*r+c] and dual[3*c+r] for r, c in enumerate(p))
               for p in permutations(range(3))):
            matching += 1
    remaining = set(candidates)
    orbits = []
    while remaining:
        representative = min(remaining)
        images = orbit(representative)
        assert images <= candidates
        orbits.append((representative, len(images)))
        remaining.difference_update(images)
    tested = (1, 1, 0, 0, 1, 1, 1, 1, 1)
    assert tested in candidates
    print(json.dumps({"count": len(candidates), "perfect_matchings": matching,
                      "orbits": orbits, "tested_orbit": len(orbit(tested))}))


if __name__ == "__main__":
    main()

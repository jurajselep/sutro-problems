"""Check the abstract cycle witness against a fixed-pencil invariant."""
from pair_masks import alternating, find_spread


def matmul(left, right):
    result = []
    for row in left:
        value = 0
        for j, right_row in enumerate(right):
            if row >> j & 1:
                value ^= right_row
        result.append(value)
    return result


def invert(matrix):
    size = len(matrix)
    basis = [row | (1 << (size + i)) for i, row in enumerate(matrix)]
    for i in range(size):
        pivot = next(j for j in range(i, size) if basis[j] >> i & 1)
        basis[i], basis[pivot] = basis[pivot], basis[i]
        for j in range(size):
            if j != i and basis[j] >> i & 1:
                basis[j] ^= basis[i]
    return [row >> size for row in basis]


def normalized(matrix_form):
    inverse = invert(matrix_form[1])
    return {i: matmul(matrix_form[i], inverse) for i in (2, 4, 8)}


def test():
    directions = [1 << i for i in range(32)]
    directions += [sum(1 << (i + 8 * j) for j in range(4)) for i in range(8)]
    rows = [(8*i + 4*k + j, 8*i + 4*k + (j + 1) % 4, tag)
            for i, (a, b, ab) in enumerate(find_spread())
            for k in range(2)
            for j, tag in enumerate((a, b, ab, b))]
    abstract = {f: alternating(rows, directions, f) for f in (1, 2, 4, 8)}
    # omegaMat4 has four independent copies of the indicated 4x4 cross-block.
    companion = [8, 9, 2, 4]
    cross = {1: [1, 2, 4, 8], 2: companion}
    cross[4] = matmul(companion, companion)
    cross[8] = matmul(companion, cross[4])
    target = {}
    for f, mat in cross.items():
        wedges = [(4*i+k, 16+4*k+j, 1)
                  for i in range(4) for k in range(4) for j in range(4)
                  if mat[i] >> j & 1]
        target[f] = alternating(wedges, directions[:32], 1)
    for label, pencil in [('Cycle witness', abstract), ('Fixed target', target)]:
        norms = normalized(pencil)
        commutes = matmul(norms[2], norms[4]) == matmul(norms[4], norms[2])
        ident = [1 << i for i in range(32)]
        from functools import reduce
        from operator import xor
        span = {tuple(reduce(xor, (row for f, row in zip((1, 2, 4, 8), r) if f & code), 0)
                      for r in zip(ident, norms[2], norms[4], norms[8])) for code in range(16)}
        closed = all(tuple(matmul(a, b)) in span for a in span for b in span)
        assert closed == (label == "Fixed target")
        print(label, "normalized span closed under multiplication:", closed)
        sq = matmul(norms[2], norms[2])
        fourth = matmul(sq, sq)
        print(label, "power basis", sq == norms[4], matmul(sq, norms[2]) == norms[8],
              "P^4=P+I", fourth == [r ^ (1 << i) for i, r in enumerate(norms[2])])
        print(label, 'normalized generators 2 and 4 commute:', commutes)


if __name__ == '__main__':
    test()

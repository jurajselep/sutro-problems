"""Path-parity representatives for the connected two-branch kernels."""
from itertools import combinations, product
from probe import gauss, inspect, quadratic


def reduced(core, parities):
    edges = []
    n = 1 + max(v for edge in core for v in edge)
    for (u, v), odd in zip(core, parities):
        if odd:
            edges.append((u, v, 1))
        else:
            edges.extend([(u, n, 1), (n, v, 1)])
            n += 1
    return n, edges


def main():
    kernels = {
        'theta': [(0, 1)] * 3,
        'figure eight': [(0, 0)] * 2,
        'dumbbell': [(0, 0), (0, 1), (1, 1)],
    }
    for name, core in kernels.items():
        elliptic = []
        for parities in product([0, 1], repeat=len(core)):
            n, edges = reduced(core, parities)
            rank, total = gauss(*quadratic(n, edges, 1))
            if total < 0:
                elliptic.append(parities)
            print(name, parities, rank, total)
        assert elliptic == ([(1, 1, 1)] if name == 'dumbbell' else [])
    edges = [(u, v, 1) for shift in [0, 3]
             for u, v in combinations(range(shift, shift + 3), 2)]
    edges.append((0, 3, 1))
    edges.extend((u, u + 1, 1) for u in range(6, 32, 2))
    result = inspect('bridged triangles plus 13 isolated edges', edges, [1])
    assert result['results'][0]['rank'] == 32
    assert result['results'][0]['gauss'] == -65536
    repaired = inspect('bridged triangles with one square slot', edges + [(0, 0, 1)], [1])
    assert repaired['results'][0]['rank'] == 32
    assert repaired['results'][0]['gauss'] == 65536


if __name__ == '__main__':
    main()

from fractions import Fraction
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, vstack

from nested_residency import Trace


def solve(trace, budget):
    versions = trace.versions
    n = len(versions)
    w = np.array([v.reads for v in versions])
    live = []
    ticks = []
    for t in sorted({v.birth for v in versions}):
        curr = frozenset(j for j, v in enumerate(versions) if v.birth <= t <= v.last)
        if any(curr <= old for old in live):
            continue
        live.append(curr)
        ticks.append(t)
    matrix = lil_matrix((n + 2 * len(live), 2 * n))
    for j in range(n):
        matrix[j, j] = matrix[j, n + j] = 1
    for i, group in enumerate(live):
        for j in group:
            matrix[n + 2 * i, j] = 1
            matrix[n + 2 * i + 1, n + j] = 1
    ub = [1] * n + [16, 9] * len(live) + [budget - trace.total]
    A = vstack([matrix, -np.tile(w, 2)], format='csr')
    cost = -np.concatenate((w, np.zeros(n)))
    lp = linprog(cost, A_ub=A, b_ub=ub, method='highs')
    if not lp.success:
        print(lp.message)
        return
    y = [Fraction(float(-x)).limit_denominator(10**5) for x in lp.ineqlin.marginals]
    assert all(x >= 0 for x in y)
    for j, col in enumerate(A.tocsc().T):
        assert sum(y[i] * int(x) for i, x in zip(col.indices, col.data)) >= -cost[j]
    lower = trace.total - sum(a * b for a, b in zip(y, ub))
    support = [(ticks[k // 2], k % 2, str(x)) for k, x in enumerate(y[n:-1]) if x]
    print(f'budget={budget} LP lower={lower} slope={y[-1]} '
          f'nonzero version prices={sum(bool(c) for c in y[:n])} cut prices={support}')
    # Recheck after eliminating version prices analytically.
    for j, v in enumerate(versions):
        prices = [sum(y[n + 2*k + b] for k, group in enumerate(live) if j in group)
                  for b in range(2)]
        expected = max(0, (1+y[-1])*v.reads-prices[0], y[-1]*v.reads-prices[1])
        assert y[j] == expected


if __name__ == '__main__':
    trace = Trace(Path(sys.argv[1]).read_text())
    for budget in range(13,19):
        solve(trace, budget)

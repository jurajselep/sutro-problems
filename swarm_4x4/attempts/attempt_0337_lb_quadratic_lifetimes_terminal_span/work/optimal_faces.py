"""Find versions forced in or out by each separate tier optimum."""
from fractions import Fraction
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

from nested_residency import Trace


def forces(trace, cap):
    vs = trace.versions
    ticks = sorted({v.birth for v in vs})
    weight = np.array([v.reads for v in vs])
    live = lil_matrix((len(ticks), len(vs)))
    for i, tick in enumerate(ticks):
        for j, v in enumerate(vs):
            if v.birth <= tick <= v.last:
                live[i, j] = 1
    result = linprog(-weight, A_ub=live.tocsc(), b_ub=[cap]*len(ticks),
                     bounds=(0, 1), method="highs")
    assert result.success
    prices = [Fraction(float(-x)).limit_denominator(10**5)
              for x in result.ineqlin.marginals]
    assert all(x >= 0 for x in prices)
    residual = [v.reads - sum(p for t, p in zip(ticks, prices) if v.birth <= t <= v.last)
                for v in vs]
    credit = cap*sum(prices) + sum(max(x, 0) for x in residual)
    assert credit == trace.total - trace.independent(cap)
    return residual, [(t, p) for t, p in zip(ticks, prices) if p]


def forced_middle_projection(trace, high_residual):
    """Relax R25 equality to the versions forced into the first 25 cells."""
    vs = trace.versions
    weight = np.array([v.reads for v in vs])
    ticks = sorted({v.birth for v in vs})
    matrix = lil_matrix((2*len(ticks), len(vs)))
    bounds = []
    for i, tick in enumerate(ticks):
        forced = 0
        for j, v in enumerate(vs):
            if v.birth <= tick <= v.last:
                matrix[2*i, j] = 1
                if high_residual[j] > 0:
                    matrix[2*i+1, j] = -1
                    forced += 1
        bounds.extend([16, 9-forced])
    result = linprog(-weight, A_ub=matrix.tocsc(), b_ub=bounds, bounds=(0, 1),
                     method="highs")
    assert result.success
    prices = [Fraction(float(-x)).limit_denominator(10**5)
              for x in result.ineqlin.marginals]
    residual = [v.reads - sum(int(x)*prices[i] for i, x in zip(col.indices, col.data))
                for v, col in zip(vs, matrix.tocsc().T)]
    credit = sum(p*b for p,b in zip(prices,bounds)) + sum(max(x, 0) for x in residual)
    assert all(p >= 0 for p in prices)
    return trace.total-credit, [(t, b, prices[2*i+b]) for i,t in enumerate(ticks)
                                for b in range(2) if prices[2*i+b]]


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        trace = Trace(Path(arg).read_text())
        low, lowcuts = forces(trace, 16)
        high, highcuts = forces(trace, 25)
        print(Path(arg).name, "lowcuts", lowcuts, "highcuts", highcuts)
        print("forced conflict", [(j, trace.versions[j], str(a), str(b))
                                  for j, (a,b) in enumerate(zip(low, high)) if a > 0 > b])

        bound, cuts = forced_middle_projection(trace, high)
        print(Path(arg).name, "forced upper-25 versions", sum(x > 0 for x in high),
              "R16 lower", bound, "prices", cuts)

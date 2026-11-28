"""Find and recheck an exact certificate for R16 + slope*R25."""
from fractions import Fraction
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

from nested_residency import Trace


def dual_certificate(trace, slope, allowed=None):
    versions = trace.versions
    n = len(versions)
    w = np.array([v.reads for v in versions])
    ticks = sorted({v.birth for v in versions})
    if allowed is None:
        allowed = [(t, b) for t in ticks for b in range(2)]
    matrix = lil_matrix((n + len(allowed), 2 * n))
    for j in range(n):
        matrix[j, j] = matrix[j, n + j] = 1
    for k, (t, b) in enumerate(allowed):
        for j, v in enumerate(versions):
            if v.birth <= t <= v.last:
                matrix[n + k, b * n + j] = 1
    objective = -np.concatenate(((1 + slope) * w, slope * w))
    result = linprog(objective, A_ub=matrix.tocsc(),
                     b_ub=[1] * n + [16 if b == 0 else 9 for _, b in allowed],
                     method="highs")
    assert result.success
    y = [Fraction(float(-x)).limit_denominator(10**5) for x in result.ineqlin.marginals]
    cuts = [(t, b, y[n + k]) for k, (t, b) in enumerate(allowed) if y[n + k] > 0]
    return cuts


def check_certificate(trace, slope, cuts):
    assert all(price >= 0 for _, _, price in cuts)
    credit = sum((16 if b == 0 else 9) * price for _, b, price in cuts)
    for v in trace.versions:
        fees = [sum(price for t, b, price in cuts if b == band and v.birth <= t <= v.last)
                for band in range(2)]
        credit += max(0, (1 + slope) * v.reads - fees[0], slope * v.reads - fees[1])
    return (1 + slope) * trace.total - credit


if __name__ == "__main__":
    trace = Trace(Path(sys.argv[1]).read_text())
    for slope in range(5):
        cuts = dual_certificate(trace, slope)
        bound = check_certificate(trace, slope, cuts)
        # Greedily delete cut rows while preserving the exact weighted bound.
        for t, b, _ in list(cuts):
            if not any((t, b) == (i, j) for i, j, _ in cuts):
                continue
            trial = dual_certificate(trace, slope, [(i, j) for i, j, _ in cuts
                                                     if (i, j) != (t, b)])
            if check_certificate(trace, slope, trial) == bound:
                cuts = trial
        print(f"slope={slope} inequality R16+{slope}*R25>={bound} "
              f"cuts={[(t, b, str(price)) for t, b, price in cuts]}")

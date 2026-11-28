"""Cross-check the binary occupancy formulation using HiGHS."""
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

from allocate import model_for, parse

def solve(tiers):
    data, _, _, demand = parse()
    model, _ = model_for(data, demand, tiers)
    proto = model.proto
    rows, cols, coefficients, lo, hi = [], [], [], [], []
    for i, con in enumerate(proto.constraints):
        assert not con.enforcement_literal
        if con.has_exactly_one():
            v = con.exactly_one.literals
            assert min(v) >= 0
            c, low, high = [1] * len(v), 1, 1
        else:
            assert con.has_linear()
            v, c = con.linear.vars, con.linear.coeffs
            low, high = con.linear.domain
        cols.extend(v)
        coefficients.extend(c)
        lo.append(low if abs(low) < 2**60 else -np.inf)
        hi.append(high if abs(high) < 2**60 else np.inf)
        rows.extend([i] * len(v))
    n = len(proto.variables)
    cost = np.zeros(n)
    for i, a in zip(proto.objective.vars, proto.objective.coeffs, strict=True):
        cost[i] += a
    matrix = coo_matrix((coefficients, (rows, cols)), shape=(len(lo), n)).tocsc()
    result = milp(cost, integrality=np.ones(n), bounds=Bounds(0, 1),
                  constraints=LinearConstraint(matrix, lo, hi),
                  options={'time_limit': 16, 'mip_rel_gap': 0})
    print(tiers, result.status, result.fun, result.mip_dual_bound, flush=True)

if __name__ == '__main__':
    for case in ([], [2], [3], [2, 3]):
        solve(case)

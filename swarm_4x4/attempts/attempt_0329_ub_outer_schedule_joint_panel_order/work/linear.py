"""HiGHS backend for the inventory model's linear constraints."""
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix


def solve_linear(model, seconds, relax):
    proto = model.proto
    count = len(proto.variables)
    row, col, data, lb, ub = [], [], [], [], []

    def add(indices, coefficients, lower, upper):
        row.extend([len(lb)] * len(indices))
        col.extend(indices)
        data.extend(coefficients)
        lb.append(lower)
        ub.append(upper)

    for constraint in proto.constraints:
        assert not constraint.enforcement_literal
        if constraint.has_linear():
            expr = constraint.linear
            assert len(expr.domain) == 2
            low, high = expr.domain
            add(list(expr.vars), list(expr.coeffs),
                -np.inf if low == -(1 << 63) else low,
                np.inf if high == (1 << 63) - 1 else high)
        else:
            kind = next(k for k in ("exactly_one", "at_most_one", "bool_or")
                        if getattr(constraint, "has_" + k)())
            xs = list(getattr(constraint, kind).literals)
            assert all(i >= 0 for i in xs)
            add(xs, [1] * len(xs), -np.inf if kind == "at_most_one" else 1,
                np.inf if kind == "bool_or" else 1)

    matrix = coo_matrix((data, (row, col)), shape=(len(lb), count)).tocsc()
    domains = [tuple(v.domain) for v in proto.variables]
    assert all(len(v) == 2 for v in domains)
    lower, upper = map(np.array, zip(*domains))
    objective = np.zeros(count)
    for idx, val in zip(proto.objective.vars, proto.objective.coeffs):
        objective[idx] = val
    lb, ub = np.array(lb), np.array(ub)
    if relax:
        equality = lb == ub
        top = ~equality & np.isfinite(ub)
        bottom = ~equality & np.isfinite(lb)
        from scipy.sparse import vstack
        equal_matrix = matrix[equality]
        equal_rhs = lb[equality]
        upper_matrix = vstack([matrix[top], -matrix[bottom]], format="csc")
        upper_rhs = np.r_[ub[top], -lb[bottom]]
        res = linprog(objective, A_eq=equal_matrix, b_eq=equal_rhs,
                      A_ub=upper_matrix, b_ub=upper_rhs, bounds=domains,
                      method="highs", options={"time_limit": seconds})
    else:
        # Inventory variables are exact affine sums of integer activations,
        # takes, and destinations. Declaring them continuous is equivalent.
        integral = [not v.name.startswith(("stock_", "arr_")) for v in proto.variables]
        res = milp(objective, integrality=integral, bounds=Bounds(lower, upper),
                   constraints=LinearConstraint(matrix, lb, ub),
                   options={"time_limit": seconds, "mip_rel_gap": 0.0})
    print("highs", res.status, res.message, "objective", res.fun,
          "nodes", getattr(res, "mip_node_count", None),
          "bound", getattr(res, "mip_dual_bound", None), flush=True)
    if relax and res.success and np.any(objective):
        scale = 1_000_000
        eq_price = np.rint(scale * res.eqlin.marginals).astype(np.int64)
        ub_price = np.minimum(0, np.rint(scale * res.ineqlin.marginals)).astype(np.int64)
        reduced = (objective.astype(np.int64) * scale
                   - equal_matrix.T @ eq_price - upper_matrix.T @ ub_price)
        floor = int(equal_rhs.astype(np.int64) @ eq_price
                    + upper_rhs.astype(np.int64) @ ub_price
                    + np.minimum(reduced * lower, reduced * upper).sum())
        assert floor <= round(res.fun * scale) + 1
        print("integer-replayed LP lower bound", floor, "/", scale, flush=True)
        return None, res.status, (floor, scale)
    if relax or res.x is None:
        return None, res.status, res.fun
    values = np.rint(res.x).astype(np.int64)
    assert np.max(np.abs(res.x - values)) <= 1e-5
    lhs = matrix @ values
    assert np.all(lhs >= lb) and np.all(lhs <= ub)
    return (lambda var: int(values[var.index])), res.status, res.fun

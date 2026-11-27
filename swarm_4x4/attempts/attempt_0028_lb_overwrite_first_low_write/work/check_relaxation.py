"""Test the integer consequences of the inequalities used in LowerBound.lean."""

from ortools.sat.python import cp_model


def solve(case, *, overwrite=True, small_cut=True):
    model = cp_model.CpModel()
    n0, n1, n4, m0, m1, m4, q0, q1, q4 = (
        model.new_int_var(0, 500, name)
        for name in ("N0", "N1", "N4", "M0", "M1", "M4", "Q0", "Q1", "Q4")
    )
    products = model.new_int_var(30, 250, "essential products")
    tier4 = model.new_int_var(44, 500, "tier four total")
    model.add(n0 >= n4)
    model.add(n1 >= n4)
    model.add(m0 >= 2 * products)
    model.add(m1 >= products)
    model.add(q0 >= 64)
    model.add(q1 >= 32)
    model.add(n0 + m0 + q0 + 2 * products >= 240)
    model.add(4 * n4 + m4 >= 112)
    model.add(tier4 >= n4 + m4 + q4 + 12)
    cut = 3 * n4 + m4 + q4
    model.add(cut >= 89)
    if small_cut:
        small_q = model.new_bool_var("Q4 <= 4")
        model.add(q4 <= 4).only_enforce_if(small_q)
        model.add(q4 >= 5).only_enforce_if(~small_q)
        model.add(cut >= 90).only_enforce_if(small_q)

    if case == "all touched":
        model.add(n0 >= 32)
        model.add(n1 >= 31)
    else:
        model.add(products >= 33)
        if overwrite:
            if case == "N0 branch":
                model.add(n0 >= 29)
            else:
                model.add(m4 >= 1)

    model.minimize(n0 + m0 + q0 + 16 + n1 + m1 + q1 + 15 + tier4 + 34 + 20 + 7)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    assert status == cp_model.OPTIMAL
    print(
        case, "overwrite =", overwrite, "small cut =", small_cut,
        "optimum =", int(solver.objective_value),
        "N0,M4,Q4 =", tuple(solver.value(var) for var in (n0, m4, q4)),
    )


if __name__ == "__main__":
    solve("all touched")
    solve("untouched", overwrite=False)
    solve("N0 branch")
    solve("M4 branch", small_cut=False)
    solve("M4 branch")

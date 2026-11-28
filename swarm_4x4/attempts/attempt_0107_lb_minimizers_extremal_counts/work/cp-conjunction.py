"""Enumerate the frozen and strengthened projections of the Lean read counts."""
from ortools.sat.python import cp_model


NAMES = "c n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25 d".split()


def enumerate_rows(cap, strengthen):
    model = cp_model.CpModel()
    variables = [model.new_int_var(0, cap, name) for name in NAMES]
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = variables

    def add(*inequalities):
        for inequality in inequalities:
            model.add(inequality)

    def either(left, right):
        selector = model.new_bool_var("")
        model.add(left).only_enforce_if(selector)
        model.add(right).only_enforce_if(~selector)

    arrival = 3*n4 + m4
    total = t0+n1+p+q1+n4+m4+q4+e4+r9+r16+r25+31
    add(
        32 <= c+n0, 31 <= c+n1, 28 <= c+n4,
        n0+2*p+64 <= t0, n0+3*p+32 <= t0,
        536+5*c <= 2*t0+2*m4+4*p,
        p+32 <= 2*q1, 528+5*c <= 4*(n1+m4+q1)+6*p,
        93 <= arrival+3*q4, 12 <= e4, 13 <= e4+q4,
        196 <= t0+m4, 34 <= r9,
        656+3*c <= 2*t0+2*n0+4*m4+4*p,
        760 <= 2*t0+2*n0+4*r9+c+4*p,
        20 <= r16, 8 <= r25, total <= cap,
    )
    either(538+5*c <= 2*t0+2*m4+4*p, 408+5*c <= 2*n0+2*m4+8*p)
    either(590+3*c <= 2*t0+2*r9+4*p, 524+3*c <= 2*t0+2*r9+2*p)
    either(q4 >= 3, 96 <= arrival+2*q4)
    either(q4 >= 2,96 <= arrival+q4)

    if strengthen:
        add(
            n0+3*p+32+d <= t0,
            p+32+2*d <= 2*q1,
            960+10*c <= 4*(n0+m4+36)+16*p+8*d,
            568+c <= 4*(r9+n1+d)+8*p,
        )
    else:
        add(d == 0)  # The frozen projection has no cancellation coordinate.

    add(
        264 <= 2*(m4+n0+d)+4*p,
        316 <= 2*(r9+c+n0+d)+4*p,
        10 <= r25,
    )
    for q, floor in enumerate((43, 42, 39)):
        same = model.new_bool_var(f"q4_is_{q}")
        model.add(q4 == q).only_enforce_if(same)
        model.add(q4 != q).only_enforce_if(~same)
        model.add(n4 + m4 >= floor).only_enforce_if(same)

    class Solutions(cp_model.CpSolverSolutionCallback):
        def __init__(self):
            super().__init__()
            self.rows = set()

        def on_solution_callback(self):
            self.rows.add(tuple(self.value(variable) for variable in variables))

    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 73
    solver.parameters.enumerate_all_solutions = True
    solutions = Solutions()
    status = solver.solve(model, solutions)
    assert status in (cp_model.OPTIMAL, cp_model.INFEASIBLE)
    print(cap, strengthen, solver.status_name(status), len(solutions.rows))
    return solutions.rows


if __name__ == "__main__":
    for cap, expected in ((441, 0), (442, 0), (443, 23)):
        assert len(enumerate_rows(cap, True)) == expected

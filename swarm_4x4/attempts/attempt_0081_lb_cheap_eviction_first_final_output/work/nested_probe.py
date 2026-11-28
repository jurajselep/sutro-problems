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
        756 <= 2*t0+2*n0+4*r9+c+4*p,
        20 <= r16, 8 <= r25, total <= cap,
    )
    either(538+5*c <= 2*t0+2*m4+4*p, 408+5*c <= 2*n0+2*m4+8*p)
    either(588+3*c <= 2*t0+2*r9+4*p, 522+3*c <= 2*t0+2*r9+2*p)
    either(q4 >= 3, 96 <= arrival+2*q4)

    if strengthen:
        add(
            n0+3*p+32+d <= t0,
            p+32+2*d <= 2*q1,
            960+10*c <= 4*(n0+m4+36)+16*p+8*d,
            564+c <= 4*(r9+n1+d)+8*p,
        )
    else:
        add(d == 0)  # The frozen projection has no cancellation coordinate.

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
    base = enumerate_rows(437, strengthen=False)
    stronger = enumerate_rows(437, strengthen=True)
    next_cap = enumerate_rows(438, strengthen=True)
    assert len(base) == 43 and all(4*(n1+m4+q1)+6*p == 528+5*c
        for c, _, n1, _, m4, _, _, p, q1, *_ in base)
    assert not stronger
    assert len(next_cap) == 14


def cut_extensions(row, require_quadratic_read=False):
    """Project one shared boundary, enumerating physically distinct address bands."""
    c, _, _, n4, m4, q4, _, _, _, e4, r9, r16, *_ = row
    assert c == 0
    model = cp_model.CpModel()
    capacities = (4, 5, 7, 32)
    states = [
        {name: model.new_int_var(0, capacity, f"{name}_{band}")
         for name in ("permanent", "operand", "pending", "input", "unread", "reused")}
        for band, capacity in enumerate(capacities)
    ]

    def total(name, start=0, stop=4):
        return sum(state[name] for state in states[start:stop])

    unread = total("unread")
    model.add_linear_constraint(unread, 1, 2)
    model.add(total("input") == 32)
    model.add(total("permanent") + total("pending") == 16)
    model.add(total("pending") >= 4)  # One unseen input affects four distinct outputs.
    model.add(total("permanent") + total("operand") >= 20 + unread)
    model.add(total("permanent", 1) + total("pending", 1) == e4)
    for capacity, state in zip(capacities, states):
        model.add(state["permanent"] + state["operand"] <= capacity)
        model.add(state["permanent"] + state["pending"] <= capacity)
        model.add(state["unread"] <= state["input"])
        model.add(state["unread"] <= state["operand"])
        model.add(state["reused"] <= state["permanent"])
    model.add(total("input", 1) <= n4)
    model.add(total("reused", 1) <= q4)
    if require_quadratic_read:
        model.add(q4 >= 1)
    for start, cost in ((1, n4+m4+q4+e4), (2, r9), (3, r16)):
        first = total("input", start) - total("unread", start)
        exits = total("permanent", start) + total("pending", start)
        model.add(first + total("operand", start) + exits + total("reused", start) <= cost)
    # In the middle band the exact read budget is the difference of thresholds.
    first_mid = total("input", 1, 2) - total("unread", 1, 2)
    model.add(first_mid + total("operand", 1, 2) + total("permanent", 1, 2)
              + total("pending", 1, 2) + total("reused", 1, 2) <= n4+m4+q4+e4-r9)

    witness = [
        *(state[name] for state in states[:2] for name in ("permanent", "operand", "pending")),
        total("pending", 2),
    ]

    if require_quadratic_read:
        solver = cp_model.CpSolver()
        return solver.solve(model) == cp_model.OPTIMAL
    # Enumerate projected witnesses, ignoring repeated assignments of the other variables.
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    projected = set()
    while (status := solver.solve(model)) == cp_model.OPTIMAL:
        values = tuple(solver.value(value) for value in witness)
        projected.add(values)
        differs = []
        for expr, value in zip(witness, values):
            guard = model.new_bool_var("differs")
            model.add(expr != value).only_enforce_if(guard)
            differs.append(guard)
        model.add_bool_or(differs)
    assert status == cp_model.INFEASIBLE
    return projected


if __name__ == "__main__":
    survived = 0
    for row in sorted(next_cap):
        extensions = cut_extensions(row)
        survived += bool(extensions)
        r9 = row[10]
        print(row, len(extensions), "example", min(extensions, default=None),
              "unaccessed final slots above 9 >=", 41-r9, flush=True)
    print("common-cut survivors", survived)
    print("conditional clean-projection scratch lemma survivors",
          sum(cut_extensions(row, require_quadratic_read=True) for row in next_cap))

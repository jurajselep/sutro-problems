"""Replay cutting planes against fractional equality points at cap 438."""
from fractions import Fraction

import z3

import search_cuts as model


def constraints():
    model.VARIABLES = dict(zip(model.NAMES, z3.Reals(" ".join(model.NAMES))))
    solver = z3.Solver()
    solver.add(*(x >= 0 for x in model.VARIABLES.values()))
    solver.add(*(model.parse(a) >= b for a, b in model.ROWS.values()))
    solver.add(*(z3.Or(*map(model.parse, branch)) for branch in model.BRANCHES))
    solver.add(model.parse(model.OBJECTIVE) <= 438)
    return solver


def assignment(solver):
    values = list(solver.model().eval(x) for x in model.VARIABLES.values())
    return tuple(Fraction(x.numerator_as_long(), x.denominator_as_long()) for x in values)


solver = constraints()
for iteration in range(8):
    assert solver.check() in (z3.sat, z3.unsat)
    if solver.check() == z3.unsat:
        print("Rational cap 438 is infeasible after", iteration, "rounding cuts")
        break
    point = assignment(solver)
    print("fractional witness", {name: str(value) for name, value in zip(model.NAMES, point) if value})
    real_variables = model.VARIABLES
    model.VARIABLES = dict(zip(model.NAMES, z3.Ints(" ".join(model.NAMES))))
    cuts = model.search([point])
    model.VARIABLES = real_variables
    if not cuts:
        print("No separating row in this search")
        break
    (coefficients, rhs), (_, terms, divisor) = min(cuts.items(), key=lambda item: (
        sum(a*x for a, x in zip(item[0][0], point)) - item[0][1],
        len(item[1][1]), item[1][2]))
    print("certificate", terms, "divisor", divisor, "bound", coefficients, rhs)
    solver.add(sum(a*x for a,x in zip(coefficients,real_variables.values())) >= rhs)

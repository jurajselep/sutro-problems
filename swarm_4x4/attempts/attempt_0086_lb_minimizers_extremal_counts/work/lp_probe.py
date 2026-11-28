"""Compare the frozen, rounded, and unrounded rational projections."""
import z3
import search_cuts as model

model.VARIABLES = dict(zip(model.NAMES, z3.Reals(" ".join(model.NAMES))))
for name, extra in (
    ("frozen", None),
    ("rounded", "c+n0+q4+t0+2*p+e4+2*r9 >= 393"),
    ("unrounded-nine-cell-budget", "2*t0+2*n0+4*r9+4*p+c >= 760"),
):
    solver = z3.Optimize()
    solver.add(*(x >= 0 for x in model.VARIABLES.values()))
    solver.add(*(model.parse(a) >= b for key, (a, b) in model.ROWS.items()
                 if key != "spill_copy9"))
    solver.add(*(z3.Or(*map(model.parse, branch)) for branch in model.BRANCHES))
    if extra is not None:
        solver.add(model.parse(extra))
    objective = solver.minimize(model.parse(model.OBJECTIVE))
    assert solver.check() == z3.sat
    print(name, objective.lower())

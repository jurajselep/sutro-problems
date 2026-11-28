"""Lift the Rust counter rows to a single table of operand-band patterns."""
import itertools
import json
from pathlib import Path
import z3

HERE = Path(__file__).resolve().parent
LIMITS = (0, 1, 4, 9, 16, 25)
BANDS = range(len(LIMITS))
CAPACITIES = (1, 3, 5, 7, 9)
N, M, Q, E = "nonmul_pure", "mul_pure", "quadratic", "exit"
GROUPS = {
    "pure_copy": ((N,), False),
    "quadratic_copy": ((Q,), False),
    "pure_addsub": ((N, N), False),
    "mixed_addsub": ((N, Q), False),
    "quadratic_addsub": ((Q, Q), False),
    "cancelling_addsub": ((Q, Q), False),
    "essential_mul": ((M, M), True),
    "other_mul": ((M, M), False),
    "mixed_mul": ((M, Q), False),
    "quadratic_mul": ((Q, Q), False),
    "exit": ((E,), False),
}
PATTERNS = {
    (group, bands): z3.Int(group + "_" + "_".join(map(str, bands)))
    for group, (categories, distinct) in GROUPS.items()
    for bands in itertools.product(BANDS, repeat=len(categories))
    if (not distinct or bands != (0, 0))
    and (len(categories) == 1 or categories[0] != categories[1] or bands[0] <= bands[1])
}


def build():
    solver = z3.SolverFor("QF_LIA")
    count = {(category, b): z3.Int(f"{category}_band{b}")
             for category in (N, M, Q, E) for b in BANDS}
    for v in PATTERNS.values():
        solver.add(v >= 0)
    for (category, b), v in count.items():
        solver.add(v == sum(
            value * tuple(zip(GROUPS[group][0], bands)).count((category, b))
            for (group, bands), value in PATTERNS.items()
        ))
    above = {(category, j): sum(count[category, b] for b in BANDS if b >= j)
             for category in (N, M, Q, E) for j in BANDS}
    total = [sum(above[category, j] for category in (N, M, Q, E)) for j in BANDS]
    solver.add(above[E, 0] == 16, above[E, 1] == 15)
    for b, capacity in enumerate(CAPACITIES):
        solver.add(count[E, b] <= capacity)
    for j, threshold in enumerate(LIMITS):
        solver.add(above[N, j] + above[M, j] >= 32 - threshold)
        if threshold <= 16:
            solver.add(above[Q, j] + above[E, j] >= 17 - threshold)
    # Each original input has a pure read, and all but c have a pure nonmul read
    # at the original address. A single address can supply at most one such input.
    essential = sum(v for (group, _), v in PATTERNS.items() if group == "essential_mul")
    cancellations = sum(v * sum(b >= 1 for b in bands)
                        for (group, bands), v in PATTERNS.items() if group == "cancelling_addsub")
    return solver, count, above, total, essential, cancellations


def run(rows):
    solver, count, above, total, essential, cancellations = build()
    witnesses = []
    for row in rows:
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = row
        solver.push()
        solver.add(essential == p, cancellations == d)
        for j, n in enumerate((n0, n1, n4)):
            solver.add(above[N, j] == n)
        for j, threshold in enumerate(LIMITS):
            solver.add(above[N, j] >= 32 - threshold - c)
        solver.add(above[M, 2] == m4, above[Q, 2] == q4, above[Q, 1] == q1,
                   total[0] == t0 + 16, above[E, 2] == e4,
                   total[3] == r9, total[4] == r16, total[5] == r25,
                   above[Q, 0] >= p + 32 + d, sum(total) == 447)
        status = solver.check()
        assert status in (z3.sat, z3.unsat), status
        if status == z3.sat:
            model = solver.model()
            assert all(z3.is_true(model.eval(constraint)) for constraint in solver.assertions())
            witnesses.append({
                "row": row,
                "bands": {category: [model.eval(count[category, b]).as_long() for b in BANDS]
                          for category in (N, M, Q, E)},
                "patterns": [[group, list(bands), model.eval(v).as_long()]
                             for (group, bands), v in PATTERNS.items() if model.eval(v).as_long()],
            })
        solver.pop()
    return witnesses


if __name__ == "__main__":
    for name in ("base", "visibility"):
        rows = [list(map(int, line.split())) for line in (HERE / f"{name}.rows").read_text().splitlines()]
        witnesses = run(rows)
        (HERE / f"{name}.witnesses.json").write_text(json.dumps(witnesses, indent=2) + "\n")
        print(f"{name}: {len(witnesses)}/{len(rows)} rows lift")
        if witnesses:
            print(witnesses[0]["row"], witnesses[0]["bands"])

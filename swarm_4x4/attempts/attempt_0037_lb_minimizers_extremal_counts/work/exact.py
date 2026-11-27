"""Cross-check each CP-SAT endpoint with exact integer arithmetic in Z3."""
import argparse
import json
from pathlib import Path
import z3
from extrema import construct, TIERS


def translate(model):
    variables = [z3.Int(v.name) for v in model.proto.variables]
    solver = z3.SolverFor("QF_LIA")
    solver.set(timeout=15000)

    def domain(expr, bounds):
        return z3.Or(*[z3.And(expr >= lo, expr <= hi)
                       for lo, hi in zip(bounds[::2], bounds[1::2])])

    for var, record in zip(variables, model.proto.variables):
        solver.add(domain(var, list(record.domain)))
    for c in model.proto.constraints:
        assert c.has_linear()
        lin = c.linear
        expr = z3.Sum(*[weight * variables[index] for index, weight in zip(lin.vars, lin.coeffs)])
        enabled = z3.And(*[variables[i] == 1 if i >= 0 else variables[-i-1] == 0
                           for i in c.enforcement_literal])
        solver.add(z3.Implies(enabled, domain(expr, list(lin.domain))))
    return solver, {x.decl().name(): x for x in variables}


def total(v):
    return z3.Sum(*[v[f"{k}{tier}"] for k in "NMQE" for tier in TIERS])


def require(s, extra, expected):
    s.push()
    s.add(*extra)
    found = s.check()
    s.pop()
    if found != expected:
        raise RuntimeError(f"expected {expected}, got {found} for {extra}")


args = argparse.Namespace(arrival=[4], cover=[4], two=False, weighted=False)
model, _, _ = construct(args)
s, v = translate(model)
rows = [json.loads(line) for line in Path("work/extrema.jsonl").read_text().splitlines()]
opt = rows[0]["optimum"]
require(s, [total(v) < opt], z3.unsat)
s.add(total(v) == opt)
for row in rows[1:]:
    x = v[row["count"]]
    lo = row["minimum"]
    hi = row["maximum"]
    require(s, [z3.Or(x < lo, x > hi)], z3.unsat)
    require(s, [x == lo], z3.sat)
    if lo != hi:
        require(s, [x == hi], z3.sat)
    print(f'{row["count"]}: [{lo}, {hi}] verified', flush=True)

args.weighted = True
model, _, _ = construct(args)
s, v = translate(model)
require(s, [total(v) <= 425], z3.unsat)
require(s, [total(v) == 426], z3.sat)
print("Weighted optimum 426 verified", flush=True)

"""Enumerate the minimizers and collapse assignments with equal projections."""
import argparse
import json
from ortools.sat.python import cp_model
from extrema import construct, solve, TIERS

parser = argparse.ArgumentParser()
parser.add_argument("--arrival", type=int, nargs="*", default=[4])
parser.add_argument("--cover", type=int, nargs="*", default=[4])
parser.add_argument("--two", action="store_true")
parser.add_argument("--endpoints", default="work/extrema.jsonl")
args = parser.parse_args()
model, variables, cost = construct(args)
optimum, _ = solve(model, variables, cost)
model.clear_objective()
model.add(cost == optimum)
if args.endpoints:
    with open(args.endpoints) as source:
        metadata = json.loads(next(source))
        assert metadata["optimum"] == optimum
        for record in map(json.loads, source):
            x = variables[record["count"]]
            model.add(x >= record["minimum"])
            model.add(x <= record["maximum"])
projection = {k: x for k, x in variables.items() if k != "a"}


class Project(cp_model.CpSolverSolutionCallback):
    def __init__(self):
        super().__init__()
        self.rows = set()

    def on_solution_callback(self):
        self.rows.add(tuple(self.value(x) for x in projection.values()))


solver = cp_model.CpSolver()
solver.parameters.num_workers = 1
solver.parameters.enumerate_all_solutions = True
solver.parameters.max_time_in_seconds = 30
callback = Project()
status = solver.solve(model, callback)
if status != cp_model.OPTIMAL:
    raise RuntimeError(solver.status_name(status))
rows = [dict(zip(projection, values)) for values in sorted(callback.rows)]
totals = {s: sorted({sum(row[f"{k}{s}"] for k in "NMQE") for row in rows}) for s in TIERS}
print(json.dumps(dict(cost=optimum, projections=len(rows), tier_totals=totals, rows=rows)))

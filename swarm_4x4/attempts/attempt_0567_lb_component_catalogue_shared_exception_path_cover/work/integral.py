"""Replay the full label-incidence relaxation with integer multiplicities."""
import json
from ortools.sat.python import cp_model
from cover import WORK, build


def integral(p, d, hs, ns):
    labels, nodes, count, rows, lo, hi = build(p, d, tuple(hs), tuple(ns))
    model = cp_model.CpModel()
    values = [model.new_int_var(0, p if i < len(labels) else d, f"n{i}") for i in range(count)]
    for row, low, high in zip(rows, lo, hi):
        model.add_linear_constraint(sum(v * values[j] for j, v in row.items()), low, high)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 2
    status = solver.solve(model)
    result = dict(high=hs, near=ns, status=solver.status_name(status))
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        vals = [solver.value(v) for v in values]
        assert all(low <= sum(v * vals[j] for j, v in row.items()) <= high
                   for row, low, high in zip(rows, lo, hi))
        result["counts"] = {i:v for i,v in enumerate(vals) if v}
    return result


if __name__ == "__main__":
    result = []
    for case in json.loads((WORK / "lp.json").read_text()):
        for row in case["trials"]:
            if row["feasible"]:
                answer = integral(case["summary"]["p"], case["summary"]["d"], row["high"], row["near"])
                result.append(answer)
                print(row["high"], row["near"], answer["status"], flush=True)
                (WORK / "integer.json").write_text(json.dumps(result))

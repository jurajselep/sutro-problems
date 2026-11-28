"""Join the two rank-loss cuts on the same 35-cell suffix boundary."""
import importlib.util
import json
import sys
from pathlib import Path

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[2]
source = next(ROOT.glob("attempts/attempt_0286*/work/probe.py"))
spec = importlib.util.spec_from_file_location("parent_probe", source)
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)
cp_model = parent.cp_model

def feasible(row, *, exit_cap, square_cap, exits, square):
    _, _, _, n4, m4, q4, t0, _, _, e4, r9, r16, r25, _ = row
    assert (r16, r25) == (20, 10)
    widths = (4, 5, 7, 9, 10)
    tails = (t0 + 16, n4 + m4 + q4 + e4, r9, r16, r25, 0)
    model = cp_model.CpModel()
    fields = "permanent exit pre pivot original untouched passive nonmul mul quad pre_nonmul pre_mul pre_quad".split()
    bands = [{k: model.new_int_var(0, tails[b]-tails[b+1], f"{k}_{b}") for k in fields}
             for b in range(5)]
    for b, (v, width) in enumerate(zip(bands, widths, strict=True)):
        perm, out, pre, pivot, original, untouched, passive, nonmul, mul, quad = [v[k] for k in fields[:10]]
        reads = tails[b] - tails[b+1]
        model.add(perm <= out)
        model.add(out <= width)
        model.add(pivot <= width - perm)
        model.add(pre + width - perm + out + pivot <= reads)
        model.add(nonmul + mul + quad + out == reads)
        model.add(sum(v[k] for k in fields[-3:]) == pre)
        for k in ("nonmul", "mul", "quad"):
            model.add(v["pre_" + k] <= v[k])
        model.add(original <= width)
        model.add(untouched <= original)
        model.add(untouched <= width - perm)
        model.add(original - untouched <= pre)
        model.add(passive <= original)
        model.add(3 * passive <= reads - width)
        model.add(nonmul >= original - passive)
        model.add(mul >= 4 * passive)
        model.add(original + 3 * passive + out <= reads)
        if b >= 3:
            model.add(passive == 0)
            model.add(nonmul - v["pre_nonmul"] >= untouched)

    def total(key, first=0):
        return sum(v[key] for v in bands[first:])

    model.add(total("permanent") <= 3)
    model.add(total("exit") == 16)
    model.add(total("exit", 1) == e4)
    model.add(total("original") == 32)
    model.add(total("pivot") == 1)
    for k, target in (("nonmul", n4), ("mul", m4), ("quad", q4)):
        model.add(total(k, 1) == target)
    high = bands[-1]
    model.add(high["permanent"] == high["exit"])
    model.add(high["pre"] == 0)
    model.add(high["pivot"] == 0)
    model.add(high["exit"] == exits)
    if exit_cap:
        model.add(high["exit"] <= 2)
    separates = model.new_bool_var("critical_seed_has_separating_functional")
    model.add(separates == square)
    if square_cap:
        model.add(35 + separates <= 25 + r25 - high["pre"])
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    result = solver.solve(model)
    if result == cp_model.INFEASIBLE:
        return None
    assert result == cp_model.OPTIMAL, solver.status_name(result)
    return [{k: solver.value(var) for k, var in v.items()} for v in bands]

if __name__ == "__main__":
    all_lifts = json.loads(next(ROOT.glob("attempts/attempt_0226*/work/joined.json")).read_text())
    lifts = {tuple(row) for row, _ in all_lifts}
    witnesses = {}
    for label, rows in (("frontier", parent.rows),
                        ("joined-0226", [row for row in parent.rows if row in lifts])):
        for name, ec, sc in (("common", False, False), ("exit", True, False),
                             ("square", False, True), ("joint", True, True)):
            solved = [((e, s), row, witness) for e in range(4) for s in range(2)
                      for row in rows
                      if (witness := feasible(row, exit_cap=ec, square_cap=sc, exits=e, square=s)) is not None]
            print(label, name, "rows", len({row for _, row, _ in solved}),
                  "branches", {f"{e},{s}": sum(pair == (e, s) for pair, _, _ in solved)
                               for e in range(4) for s in range(2)})
            if name == "joint":
                witnesses[label] = solved
    (WORK / "joint_witnesses.json").write_text(json.dumps(witnesses, indent=2) + "\n")

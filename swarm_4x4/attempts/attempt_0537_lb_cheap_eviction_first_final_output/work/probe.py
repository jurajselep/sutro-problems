"""Couple original versions at one rank-loss cut to finalized output support."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PRIOR, = HERE.parents[1].glob("attempt_0478*")
previous = runpy.run_path(str(PRIOR / "work/probe.py"))
solve = previous["solve"]
rows, cp, Solver = (previous[key] for key in ("rows", "cp", "Solver"))
profiles = json.loads((PRIOR / "work/placements.json").read_text())

def label_support(labels):
    return 4 * (len({i for i, _ in labels}) + len({j for _, j in labels}))

grid = [(i, j) for i in range(4) for j in range(4)]
supports = {
    p: sorted({label_support(labels) for labels in combinations(grid, p)})
    for p in range(4)
}
assert supports == {0: [0], 1: [8], 2: [12, 16], 3: [16, 20, 24]}

def test(profile, shape=None, span=False):
    captured = []
    class Capture:
        def __init__(self):
            self.parameters = Solver().parameters

        def solve(self, model):
            captured.append(model)
            return cp.INFEASIBLE

    solve.__globals__["Solver"] = Capture
    try:
        solve(rows[profile["row_id"]], *profile["key"], strengthen=2)
    finally:
        solve.__globals__["Solver"] = Solver
        cp.CpSolver = Solver
    model, = captured
    fields = {v.name: model.get_int_var_from_proto_index(i)
              for i, v in enumerate(model.proto.variables)}
    def vector(name):
        return [fields[f"{name}_{b}"] for b in range(5)]
    originals, virgin = vector("input"), vector("untouched")
    nonmul, mul = vector("nonmul_pre"), vector("mul_pre")
    permanent = vector("final")
    used = [model.new_int_var(0, 32, f"support_{b}") for b in range(5)]
    for b in range(5):
        model.add(used[b] <= originals[b] - virgin[b])
        model.add(used[b] <= nonmul[b] + mul[b])
    if shape:
        count, required, matching = shape
        model.add(sum(permanent) == count)
        model.add(sum(used) == required)
        model.add(sum(mul) >= 8 * matching)
        if span:
            model.add(sum(mul) >= required)
    for p, values in supports.items():
        flag = model.new_bool_var(f"finalized_{p}")
        model.add(sum(permanent) == p).only_enforce_if(flag)
        model.add(sum(permanent) != p).only_enforce_if(~flag)
        model.add(sum(used) >= values[0]).only_enforce_if(flag)
    solver = Solver()
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    assert status in (cp.OPTIMAL, cp.INFEASIBLE)
    if status == cp.OPTIMAL:
        return {n: solver.value(v) for n, v in fields.items()} | {"support": [solver.value(v) for v in used]}
    return None

if __name__ == "__main__":
    results = [{k: p[k] for k in ("row_id", "key")} | {"witness": test(p)} for p in profiles]
    for e in (0, 1):
        group = [p for p in results if p["key"][0] == e]
        live = [p for p in group if p["witness"]]
        print(e, len(group), len(live), len({p["row_id"] for p in live}),
              Counter(p["key"][1] for p in group if not p["witness"]), flush=True)
    (HERE / "support_results.json").write_text(json.dumps(results) + "\n")

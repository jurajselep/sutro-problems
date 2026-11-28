"""Check whether the 448 count rows can spend their lone high prefix read on recovery."""
from pathlib import Path

root = Path(__file__).resolve().parents[2]
base, = root.glob("attempt_0286_*/work/probe.py")
source = base.read_text()
old = "initial_high=None, high_exit_min=None, exit_cap=True):"
new = "initial_high=None, high_exit_min=None, exit_cap=True, prefix=()):"
assert source.count(old) == 1
source = source.replace(old, new)
point = "    solver = cp_model.CpSolver()"
assert source.count(point) == 1
source = source.replace(point, """    for key in prefix:
        model.add(sum(s[key + "_pre"] for s in band[3:]) >= 1)
""" + point)
namespace = {"__file__": str(base), "__name__": "prefix_frontier_baseline"}
exec(compile(source, str(base), "exec"), namespace)
rows, check = namespace["rows"], namespace["check"]
for case in ((), ("nonmul",), ("quad",), ("nonmul", "quad")):
    retained = sum(check(r, True, prefix=case) is not None for r in rows)
    print(case, retained, len(rows), flush=True)

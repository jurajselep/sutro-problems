"""Add attempt 0573's exact pivot-arrival cut to the two-cut projection."""
import json
from pathlib import Path
import runpy

from z3 import And, Implies, Not, Solver, sat, unsat

work = Path(__file__).resolve().parent
joined = runpy.run_path(str(work / "join_probe.py"))
prior = joined["prior"]
new, row, inner = (joined[k] for k in ("new", "row", "inner"))
count, b = (joined[k] for k in ("count", "b"))
exact_arrival = [Not(bit) for bit in new[:16]] + [
    Implies(new[b(k,j)], And(inner[k], count(inner) == 1))
    for k in range(4) for j in range(4)
]
results = []
for profile in prior["profiles"]:
    record = {"profile": profile}
    for label, extra in [("arrival_only", []), ("also_flattening", joined["flattening"]),
                         ("also_no_double", [*joined["flattening"], joined["double"] == 0])]:
        solver = Solver()
        solver.add(*prior["base"], *prior["profile_constraints"](profile),
                   *joined["common"], *exact_arrival, *extra)
        witnesses = {}
        for width in range(1,5):
            for depth in range(1,4):
                for arrivals in range(2):
                    status = solver.check(count(row) == width, count(inner) == depth,
                                          count(new) == arrivals)
                    assert status in (sat, unsat)
                    if status == sat:
                        model = solver.model()
                        witnesses[f"{width}/{depth}/{arrivals}"] = {
                            "opened": [u for u, x in enumerate(joined["opened"])
                                       if bool(model.eval(x))],
                            "new": [u for u,x in enumerate(new) if bool(model.eval(x))],
                            "touching": model.eval(joined["touch"]).as_long(),
                            "tail_touching": model.eval(joined["tail_touch"]).as_long(),
                            "double": model.eval(joined["double"]).as_long(),
                            "tail_double": model.eval(joined["tail_double"]).as_long(),
                        }
        record[label] = witnesses
    results.append(record)
    print(profile, {k: len(v) for k,v in record.items() if k != "profile"}, flush=True)
(work / "arrival_join.json").write_text(json.dumps(results, indent=2) + "\n")

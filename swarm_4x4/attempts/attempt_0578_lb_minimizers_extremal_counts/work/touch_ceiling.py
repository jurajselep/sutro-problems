"""Find the sharp uniform touching-product ceiling in the joined relaxation."""
import json
from pathlib import Path
import runpy

from z3 import Solver, sat, unsat

work = Path(__file__).resolve().parent
joined = runpy.run_path(str(work / "join_probe.py"))
prior = joined["prior"]
results = []
for profile in prior["profiles"]:
    row = {"profile": profile}
    for label, rank_restrictions in (
        ("rank_two_allowed", []), ("rank_two_forbidden", [joined["double"] == 0])
    ):
        solver = Solver()
        solver.add(*prior["base"], *prior["profile_constraints"](profile),
                   *joined["common"], *joined["flattening"], *rank_restrictions)
        lo, hi = 0, profile[0]
        while lo < hi:
            cap = (lo + hi) // 2
            solver.push()
            solver.add(joined["touch"] <= cap)
            status = solver.check()
            assert status in (sat, unsat)
            solver.pop()
            if status == sat:
                hi = cap
            else:
                lo = cap + 1
        assert solver.check(joined["touch"] == lo) == sat
        witness = solver.model()
        assert solver.check(joined["touch"] < lo) == unsat
        row[label] = dict(minimum_touching=lo,
                          prefix_products=witness.eval(joined["front"]).as_long(),
                          suffix_touching=witness.eval(joined["tail_touch"]).as_long(),
                          rank_two=witness.eval(joined["double"]).as_long())
    results.append(row)
    print(row, flush=True)
(work / "touch_ceiling.json").write_text(json.dumps(results, indent=2) + "\n")

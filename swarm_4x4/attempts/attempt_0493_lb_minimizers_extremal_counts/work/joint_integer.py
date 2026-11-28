"""Test common-cut residency and adjacent deadline demands on pinned cap-448 rows."""
from collections import defaultdict
import json
from pathlib import Path
import runpy

work = Path(__file__).resolve().parent
peer = next(work.parents[1].glob("attempt_0478*/work"))
namespace = runpy.run_path(str(peer / "probe.py"))
solve = namespace["solve"]
rows = namespace["rows"]
cp = namespace["cp"]
base_solver = namespace["Solver"]
profiles = [p for p in json.loads((peer / "witnesses.json").read_text()) if p["baseline"]]


def joint(profile, before, after):
    class BoundSolver:
        def __init__(self):
            self.delegate = base_solver()
            self.parameters = self.delegate.parameters

        def solve(self, model):
            fields = {v.name: model.get_int_var_from_proto_index(i)
                      for i, v in enumerate(model.proto.variables)}
            original = fields["input_4"]
            quad = fields["quad_4"]
            exits = fields["exit_4"]
            quad_pre = fields["quad_pre_4"]
            # At the saturated cut the same high addresses each contribute
            # exactly one suffix read or exit. A paid quadratic source must
            # be the quadratic version already live there.
            model.add(quad == fields["quadratic_residents_4"])
            model.add(original == fields["untouched_4"])
            model.add(original == fields["original_residents_4"])
            first = model.new_int_var(0, 10, "rank_before_cut")
            second = model.new_int_var(0, 10, "rank_after_cut")
            model.add(first + second + original + exits <= 10)
            model.add(first <= quad_pre)
            model.add(second <= quad - quad_pre)
            model.add(first >= before)
            model.add(second >= after)
            return self.delegate.solve(model)

        def value(self, variable):
            return self.delegate.value(variable)

    solve.__globals__["Solver"] = BoundSolver
    try:
        return solve(rows[profile["row_id"]], profile["exits"], profile["pivot"],
                     *profile["permanent"], strengthen=2)
    finally:
        cp.CpSolver = base_solver
        solve.__globals__["Solver"] = base_solver


counts = defaultdict(list)
witnesses = {}
for before, after in [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0)]:
    for profile in profiles:
        ans = joint(profile, before, after)
        key = (before, after, profile["exits"])
        counts[key]
        if ans is not None:
            counts[key].append(profile["row_id"])
            witnesses.setdefault(":".join(map(str, key)), {"profile": profile["row_id"],
                                                             "assignment": ans})
    for exits in (0, 1):
        surviving = counts[before, after, exits]
        print(f"rank before={before} after={after} exits={exits}: "
              f"{len(surviving)} profiles, {len(set(surviving))}/21 rows", flush=True)
(work / "joint_integer.json").write_text(json.dumps(dict(
    counts={":".join(map(str, k)): dict(profiles=len(v), rows=sorted(set(v)))
            for k, v in counts.items()}, witnesses=witnesses), indent=2) + "\n")

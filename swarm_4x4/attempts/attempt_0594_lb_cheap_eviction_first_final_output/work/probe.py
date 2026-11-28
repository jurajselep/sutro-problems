"""Enumerate address-band refinements of the exact LB-36 arrival branches."""
import json
from pathlib import Path

from z3 import If, Int, Solver, sat, unsat

work = Path(__file__).resolve().parent
attempts = work.parents[1]
source = next(attempts.glob("attempt_0573_*/work/probe.py"))
context = {"__file__": str(source)}
setup = source.read_text().split("\nresults = []", 1)[0]
exec(compile(setup, str(source), "exec"), context)
prev, base, exact, pins_source = (context[key] for key in ("prev", "common", "exact", "prior"))
opened, new, outer, inner, prefix = (context[key] for key in
                                     ("opened", "new", "outer", "inner", "prefix_reads"))
size = context["cardinality"]
home, other = Int("arrival_band"), Int("other_pivot_band")
home_rules = [size(opened) + If(home == 0, 1, 0) <= 16 + prefix]
# A branch entering the middle or high band leaves every cheap original
# available to have been opened. The other pivot read can use any band.
after = [prefix + If(home > 0, 1, 0) + If(other > 0, 1, 0) + 19 <= prev["r16"],
         If(home == 2, 1, 0) + If(other == 2, 1, 0) + 10 <= prev["r25"]]
results = []
for profile, saved in zip(prev["profiles"], pins_source["free"], strict=True):
    quiet = set(saved["witness"]["unopened"])
    for scope in ("free", "pinned-A", "pinned-B"):
        mapping = context["transpose"] if scope == "pinned-B" else range(32)
        pins = [] if scope == "free" else [o == (mapping[i] not in quiet) for i, o in enumerate(opened)]
        solver = Solver()
        solver.add(*prev["base"], *prev["profile_constraints"](profile), *base, *exact,
                   *pins, *home_rules, size(inner) == 1, size(new) == 1)
        solver.push()
        solver.add(prev["r16"] != 20)
        assert solver.check() == unsat, "Projected arrival rows must have R16 = 20"
        solver.pop()
        rows = []
        for height in range(1, 5):
            for pre in range(2):
                for arriving in range(3):
                    for partner in range(3):
                        solver.push()
                        solver.add(size(outer) == height, prefix == pre, home == arriving, other == partner)
                        status = solver.check()
                        assert status in (sat, unsat), status
                        if status == sat:
                            solver.add(*after)
                            status = solver.check()
                            assert status in (sat, unsat), status
                            # At R25 = 10 the prior equality case allows no
                            # repeated high address. The non-arrival source
                            # must be the destination, since the first-read
                            # original is read before overwrite in the tail.
                            row = dict(height=height, prefix=pre, arrival_band=arriving,
                                       partner_band=partner, strict_tail=status == sat,
                                       prior_destination_charge=(
                                           arriving < 2 and partner < 2 and pre + partner <= 1
                                       ))
                            if status == sat:
                                model = solver.model()
                                row["opened"] = [i for i, o in enumerate(opened) if bool(model.eval(o))]
                                row["new"] = [i for i, n in enumerate(new) if bool(model.eval(n))]
                            rows.append(row)
                        solver.pop()
        print(profile, scope, "bands", len(rows),
              "prior destination", sum(r["prior_destination_charge"] for r in rows),
              "strict tail", sum(r["strict_tail"] for r in rows), flush=True)
        results.append(dict(profile=profile, scope=scope, rows=rows))
(work / "results.json").write_text(json.dumps(results, indent=2) + "\n")

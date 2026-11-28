"""Measure attempt 0574's exterior ranks on the joined arrival witnesses."""
from functools import cache
from math import comb
from pathlib import Path
import sys
import json
import runpy

work = Path(__file__).resolve().parent
peer = runpy.run_path(str(next(work.parents[1].glob("attempt_0574_*/work/koszul_probe.py"))))
exterior_rank, tensor = (peer[k] for k in ("exterior_rank", "tensor"))
universe = set(range(32))

@cache
def floor(opened, degrees=range(3)):
    unopened = sorted(universe.difference(opened))
    d = len(unopened)
    terms = tensor(unopened)
    measurements = []
    for side in ("V", "O"):
        for degree in degrees:
            rank = exterior_rank(terms, d, degree, side)
            divisor = comb(d-1, degree)
            measurements.append((side, degree, rank, divisor, (rank + divisor - 1) // divisor))
    return max(x[-1] for x in measurements)

if "--deep" in sys.argv:
    prior = json.loads((work / "exterior_join.json").read_text())
    all_witnesses = json.loads((work / "arrival_join.json").read_text())
    for row, witnesses in zip(prior, all_witnesses, strict=True):
        tight = min(row["shapes"], key=lambda w: min(w["before_slack"], w["through_slack"]))
        witness = witnesses["also_no_double"][tight["shape"]]
        opened, new = witness["opened"], witness["new"]
        print(row["profile"], tight["shape"],
              floor(tuple(opened), range(3, 5)),
              floor(tuple(sorted(opened + new)), range(3, 5)), flush=True)
    raise SystemExit

results = []
for record in json.loads((work / "arrival_join.json").read_text()):
    p = record["profile"][0]
    shapes = []
    for shape, witness in record["also_no_double"].items():
        opened, new = witness["opened"], witness["new"]
        pre, post = floor(tuple(opened)), floor(tuple(sorted(opened + new)))
        # The relaxed minimum prefix count is three; the pivot consumes one slot.
        shapes.append(dict(shape=shape, before=pre, through=post,
                           before_slack=p-3-pre, through_slack=p-4-post))
    print(record["profile"], "minimum slot slack",
          min(min(w["before_slack"], w["through_slack"]) for w in shapes), flush=True)
    results.append(dict(profile=record["profile"], shapes=shapes))
(work / "exterior_join.json").write_text(json.dumps(results, indent=2) + "\n")

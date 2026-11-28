"""Check all one-move tail chronologies for the rows with relaxed witnesses."""
from collections import Counter
import json
from pathlib import Path
from random import Random
import runpy

from joint_resident import solve

HERE = Path(__file__).resolve().parent
probe = runpy.run_path(str(HERE / "check-integer.py"))
rows = json.loads(probe["ARCHIVE"].read_text())["paths"]
tested = json.loads((HERE / "initial-residency.json").read_text())
targets = sorted({i for i, *_ in tested})
for i in targets:
    outcomes = Counter()
    for move, plan in probe["candidate_orders"](rows[i], Random(466 + i)):
        status = solve(plan, seconds=1, initial_live=True, joined=True, free_input_tiers=True)["status"]
        outcomes[status] += 1
        if status != "INFEASIBLE":
            print(i, move, status, flush=True)
    print(i, dict(outcomes), flush=True)

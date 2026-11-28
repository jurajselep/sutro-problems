"""Identify which joined restrictions cut the rank-only witnesses."""
import json
from pathlib import Path
import runpy

from joint_resident import solve

HERE = Path(__file__).resolve().parent
probe = runpy.run_path(str(HERE / "check-integer.py"))
rows = json.loads(probe["ARCHIVE"].read_text())["paths"]
records = json.loads((HERE / "free-input-tiers.json").read_text())
for index, move, base, joined in records:
    assert base == "OPTIMAL" and joined == "INFEASIBLE"
    src, dst = move
    order = rows[index]["events"].copy()
    order.insert(dst, order.pop(src))
    record = dict(rows[index], events=order)
    keys = ((False, False), (False, True), (True, False))
    statuses = [
        solve(record, seconds=4, initial_live=True, free_input_tiers=True,
              joined=True, window_budget=window, final_linear=final)["status"]
        for window, final in keys
    ]
    print(index, move, statuses, flush=True)

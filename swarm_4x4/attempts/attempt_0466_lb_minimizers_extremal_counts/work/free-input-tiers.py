"""Retry surviving chronologies with all initial inputs present and read."""
import json
from pathlib import Path
from random import Random
import runpy

from joint_resident import solve, load_ir

HERE = Path(__file__).resolve().parent
probe = runpy.run_path(str(HERE / "check-integer.py"))
results = json.loads((HERE / "joint-integer.json").read_text())
rows = json.loads(probe["ARCHIVE"].read_text())["paths"]
control = load_ir(HERE.parent / "candidate/best_4x4.ir")
control["fixed_finals"] = sorted(
    max(i for i, event in enumerate(control["events"]) if event[1] == a)
    for a in control["exits"]
)
print("665", solve(control, seconds=30, joined=True, initial_live=True, free_input_tiers=True)["status"], flush=True)
checks = []
for index, entries in enumerate(results):
    for move, _, status in entries["checks"]:
        if status != "OPTIMAL":
            continue
        event_order = rows[index]["events"].copy()
        if move is not None:
            src, dst = move
            event_order.insert(dst, event_order.pop(src))
        record = dict(rows[index], events=event_order)
        baseline = solve(record, seconds=8, initial_live=True, free_input_tiers=True)["status"]
        joined = solve(record, seconds=8, initial_live=True, free_input_tiers=True, joined=True)["status"]
        item = [index, move, baseline, joined]
        checks.append(item)
        print(item, flush=True)
(HERE / "free-input-tiers.json").write_text(json.dumps(checks, indent=2) + "\n")

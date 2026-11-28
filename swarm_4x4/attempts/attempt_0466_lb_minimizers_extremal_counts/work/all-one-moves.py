"""Run both envelope screens for all archived rows before invoking CP-SAT."""
from collections import Counter
from pathlib import Path
from random import Random
import runpy
import json

from joint_resident import solve

HERE = Path(__file__).resolve().parent
scope = runpy.run_path(str(HERE / "linear-envelope.py"))
rows = scope["rows"]
counts = Counter()
witnesses = []
for i, row in enumerate(rows):
    stats = Counter()
    for move, plan in scope["scope"]["candidate_orders"](row, Random(466 + i)):
        stats["quadratic"] += 1
        if scope["result"](plan["events"], row["row"][7])[0]:
            continue
        stats["both"] += 1
        status = solve(plan, seconds=1, joined=True, initial_live=True, free_input_tiers=True)["status"]
        stats[status] += 1
        if status != "INFEASIBLE":
            witnesses.append([i, move, status])
    counts.update(stats)
    print(i, dict(stats), flush=True)
print("total", dict(counts), flush=True)
(HERE / "all-one-moves-survivors.json").write_text(json.dumps(witnesses, indent=2) + "\n")

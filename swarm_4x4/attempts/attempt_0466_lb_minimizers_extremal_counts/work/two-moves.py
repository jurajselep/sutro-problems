"""Widen the chronology neighborhood after the one-move rejection."""
from collections import Counter
from pathlib import Path
from random import Random
import runpy

from joint_resident import solve

HERE = Path(__file__).resolve().parent
scope = runpy.run_path(str(HERE / "linear-envelope.py"))
rows = scope["rows"]
tier = scope["tier"]
rank_envelope = scope["scope"]["tier_envelope"]
rng = Random(466)
for i in (3, 4, 10):
    row = rows[i]
    original = row["events"]
    stats = Counter()
    for _ in range(2400):
        events = original.copy()
        moves = [rng.sample(range(len(events) - 45, len(events)), 2) for _ in range(2)]
        for src, dst in moves:
            events.insert(dst, events.pop(src))
        bounds = rank_envelope(events)
        if not all(bounds[tier(a)] >= 4 for a in row["exits"]):
            continue
        stats["quadratic"] += 1
        if scope["result"](events, row["row"][7])[0]:
            continue
        stats["both"] += 1
        if stats["both"] <= 8:
            status = solve(dict(row, events=events), seconds=4, joined=True,
                           initial_live=True, free_input_tiers=True)["status"]
            stats[status] += 1
            if status != "INFEASIBLE":
                print(i, moves, status, flush=True)
    print(i, dict(stats), flush=True)

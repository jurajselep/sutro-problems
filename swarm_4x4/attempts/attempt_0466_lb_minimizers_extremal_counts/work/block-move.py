"""Try moving complete staging sequences that single-instruction moves break."""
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
for i, row in enumerate(rows):
    original = row["events"]
    size = len(original)
    cases = [(start, width, dest)
             for width in (2, 3, 4, 5)
             for start in range(size - 35, size - width + 1)
             for dest in range(size - 35, size - width + 1) if start != dest]
    rng.shuffle(cases)
    match = None
    for start, width, dest in cases:
        rest = original[:start] + original[start + width:]
        events = rest[:dest] + original[start:start + width] + rest[dest:]
        bounds = rank_envelope(events)
        if (all(bounds[tier(a)] >= 4 for a in row["exits"])
                and not scope["result"](events, row["row"][7])[0]):
            status = solve(dict(row, events=events), seconds=1, joined=True,
                           initial_live=True, free_input_tiers=True)["status"]
            match = (start, width, dest, status)
            break
    print(i, match, flush=True)

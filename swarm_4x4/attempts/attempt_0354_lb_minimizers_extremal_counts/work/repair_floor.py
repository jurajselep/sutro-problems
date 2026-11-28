"""Ablate the derivative cut by minimizing high one-touch rank deficits."""
from collections import Counter
import json

from joined_recolor import SWARM, WORK, solve

sources = [
    next((SWARM / "attempts").glob("attempt_0323_*/work/traces448.json")),
    next((SWARM / "attempts").glob("attempt_0341_*/work/repaired_traces.json")),
]
results = {}
for src in sources:
    records = json.loads(src.read_text())
    if isinstance(records, dict):
        records = records["paths"]
    outcomes = [solve(trace, "min-repairs") for trace in records]
    results[src.name] = outcomes
    print(src.name, Counter(r["status"] for r in outcomes),
          Counter((r.get("repairs"), r.get("lower")) for r in outcomes), flush=True)
(WORK / "repair_floor.json").write_text(json.dumps(results, indent=2) + "\n")

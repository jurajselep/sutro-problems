"""Replay the joined projection and sliced inequality on the same archived histories."""
import json
from pathlib import Path
import sys
from z3 import Int, Solver, sat

work = Path(__file__).resolve().parent
attempts = work.parents[1]
sys.path.insert(0, str(next(attempts.glob("attempt_0488_*/work"))))
from overlap_probe import best_intervals
from slice_probe import build, CAPS, SOURCE

frontier = next(attempts.glob("attempt_0237_*/work/frontier448.txt"))
directions = {}
for line in frontier.read_text().splitlines():
    metadata, counters = line.split("|")
    directions.setdefault(tuple(map(int, counters.split())), set()).add(int(metadata.split()[1]))

model = json.loads((work / "join.json").read_text())
profiles = [entry["profile"] for entry in model["two-major"]]
admitted = {tuple(profile[:3]) for profile in profiles}
pair = (7, 10)
results = []
for path in json.loads(SOURCE.read_text())["paths"]:
    row = tuple(path["row"])
    frequent, products = row[0], row[7]
    if not any((products, frequent, distinct) in admitted for distinct in directions.get(row, [])):
        continue
    actual, paired = best_intervals(*build(path["inputs"], path["events"], path["exits"]), False, (pair,))
    floors, selectors = paired[pair]
    reads = [Int(f"read_{s}") for s in CAPS]
    planner = Solver()
    for var, observed, demand in zip(reads, actual, floors):
        planner.add(var == observed, var >= demand)
    results.append(dict(row=row, actual=actual, floors=floors, selectors=selectors, survives=planner.check()==sat))

for result in results:
    print(result["row"], "reads", result["actual"], "demand", result["floors"], "survives", result["survives"])
print("fixed histories", len(results), "survive", sum(row["survives"] for row in results))
(work / "sliced_join.json").write_text(json.dumps(results, indent=2) + "\n")

"""Locate tier-one linear hazards independently of CP-SAT."""
import json
from pathlib import Path
from random import Random
import runpy

HERE = Path(__file__).resolve().parent
scope = runpy.run_path(str(HERE / "check-integer.py"))
tier = scope["tier"]
rows = json.loads(scope["ARCHIVE"].read_text())["paths"]


def result(events, required_products):
    linear = 1  # Grant the most favorable initial condition at address one.
    blocked = []
    total = 0
    for i, (op, dst, ports, *_) in enumerate(events):
        sources = [linear if tier(a) == 1 else 1 for a in ports]
        if op == "mul":
            total += 1
            if not all(sources):
                blocked.append(i)
        if tier(dst) == 1:
            linear = 0 if op == "mul" else int(any(sources))
    return total - len(blocked) < required_products, blocked


if __name__ == "__main__":
    checks = json.loads((HERE / "free-input-tiers.json").read_text())
    for index, move, *_ in checks:
        src, dst = move
        events = rows[index]["events"].copy()
        events.insert(dst, events.pop(src))
        print(index, move, result(events, rows[index]["row"][7]))
    for index in sorted({i for i, *_ in checks}):
        changed = list(scope["candidate_orders"](rows[index], Random(466 + index)))
        ruled_out = sum(result(r["events"], r["row"][7])[0] for _, r in changed)
        print(index, "one moves ruled out by linear envelope", ruled_out, "of", len(changed))

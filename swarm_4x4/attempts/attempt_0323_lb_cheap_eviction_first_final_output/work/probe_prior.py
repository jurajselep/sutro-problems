"""Audit prior two-output paths against physical unread-input and identity budgets."""
import json
from pathlib import Path

attempts = Path(__file__).resolve().parents[2]
data = json.loads(next(attempts.glob("attempt_0261*/work/paths448.json")).read_text())
for record in data["paths"]:
    initial = {int(address) for address in data["initial"]}
    unread = initial.copy()
    evicted = set()
    for op, dst, operands, _, final in record["events"]:
        unread.difference_update(address for address, _ in operands)
        if dst in unread:
            evicted.add(dst)
            unread.remove(dst)
    record["missed"] = sorted(unread | evicted)
rejected = [entry for entry in data["paths"] if entry["missed"]]
print(f"Prior paths violating first-read-before-eviction: {len(rejected)}/{len(data['paths'])}")
print("Missing original addresses by row:", [r["missed"] for r in data["paths"]])

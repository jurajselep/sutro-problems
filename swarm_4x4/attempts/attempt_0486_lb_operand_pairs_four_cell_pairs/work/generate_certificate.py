"""Project rejected assignments onto the counters used by the Lean theorem."""
import json
from pathlib import Path

work = Path(__file__).parent
rejected = set()
remaining = set()
for archive in ("502", "622"):
    for case in json.loads((work / f"hall-{archive}.json").read_text()):
        row = case["row"]
        bucket = remaining if case["limited"] else rejected
        bucket.add((row[7], case["distinct"], 4+row[4]+row[1], row[-1]))
assert not rejected & remaining
print(f"{len(rejected)} rejected, {len(remaining)} remaining counter combinations")


def format_table(cases):
    return ",\n".join("  ⟨%d, %d, %d, %d⟩" % row for row in sorted(cases))


template = (work / "MixedSupplyRows.template").read_text()
(work / "MixedSupplyRows.lean").write_text(
    template.replace("ROW_TABLE", format_table(rejected)).replace(
        "REMAINING_TABLE", format_table(remaining)))

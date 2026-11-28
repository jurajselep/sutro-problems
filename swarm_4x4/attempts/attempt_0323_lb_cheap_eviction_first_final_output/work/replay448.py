"""Replay the finite witnesses without running the scheduler."""
import json
from collections import Counter

from residency import HERE, replay, selected_rows

records = json.loads((HERE / "traces448.json").read_text())["paths"]
assert [tuple(record["row"]) for record in records] == selected_rows()
for record in records:
    events = record["events"]
    row, cost, masks, final_masks = replay(events, record["inputs"], record["exits"])
    assert row == tuple(record["row"]) and cost == 448
    assert masks == record["masks"] and final_masks == record["output_masks"]
    assert masks[-1] == 15 and final_masks[-1] == 65535
    high_occurrences = Counter(a for _, _, sources, _, _ in events for a in sources if a > 25)
    assert len(high_occurrences) == 10 and max(high_occurrences.values()) == 1
print(f"{len(records)} exact-cost paths, each with ten distinct above-25 reads.")
print("Cheap occupancy histories:", sorted({tuple(dict.fromkeys(r["masks"])) for r in records}))

"""Check all two-crossing witnesses and summarize their destination tiers."""
from collections import Counter
import json

from probe import HERE, SOURCE, replay, tier

records = json.loads(SOURCE.read_text())["paths"]
witnesses = {}
for name in ("free-typed-strict-cross2.json", "free-typed-strict-cross2-hint.json"):
    candidates = json.loads((HERE / name).read_text())
    witnesses.update({int(i): p for i, p in candidates.items()
                      if p["status"] in ("OPTIMAL", "FEASIBLE")})

assert sorted(witnesses) == list(range(len(records)))
destinations = Counter()
for i, record in enumerate(records):
    path = witnesses[i]
    replay(record, path, "free", typed=True, strict=True)
    moves = [
        d for event, d in zip(record["events"], path["writes"])
        if d and tier(d) != tier(event[1])
    ]
    assert len(moves) == 2 and any(d > 25 for d in moves)
    destinations.update(moves)

print(f"{len(witnesses)} independently replayed paths, each with two observed tier changes.")
print("Final-subset sequences:", len({tuple(p["masks"]) for p in witnesses.values()}))
print("Changed destinations:", dict(sorted(destinations.items())))

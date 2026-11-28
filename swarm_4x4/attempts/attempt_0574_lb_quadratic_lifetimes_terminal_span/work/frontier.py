"""Evaluate the same exterior map on the saved aggregate witnesses."""
import json
from koszul_probe import ATTEMPTS, exterior_rank, tensor

source = next(ATTEMPTS.glob("attempt_0540_*/work/cut_probe.json"))
for row in json.loads(source.read_text())["free"]:
    w = row["witness"]
    u = w["unopened"]
    d = len(u)
    t = tensor(u)
    ranks = [(exterior_rank(t, d, p, "V"), p) for p in range(3)]
    r0, _ = ranks[0]
    r1, _ = ranks[1]
    r2, _ = ranks[2]
    binom2 = (d - 1) * (d - 2) // 2
    exterior_floor = max(r0, (r1 + d - 2) // (d - 1), (r2 + binom2 - 1) // binom2)
    slots = w["cut_counters"]["p"] - w["prefix_products"]
    print(row["profile"], "ranks", (r0, r1, r2), "floor at D=0", exterior_floor,
          "suffix slots", slots, "slack", slots - exterior_floor)

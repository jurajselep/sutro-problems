"""Measure remaining four-cell spill capacity over the common rank-loss ledger."""
import json
from common_ledger import WORK, lift

archive = next(WORK.parents[2].glob("attempts/attempt_0226*/work/witnesses.json"))
for entry in json.loads(archive.read_text()):
    row, family = entry["row"], entry["family"]
    maxima = []
    for exits in range(3):
        capacity = 0
        assert lift(row, family, exits, 0, True, True, True)
        for minimum in range(1, 6):
            if not lift(row, family, exits, 0, True, True, True, minimum):
                break
            capacity = minimum
        maxima.append(capacity)
    print(*family, "|", *row, "| maximum per exit count", *maxima, flush=True)

"""Conditional cap-448 screen for recovery strictly before the rank-loss pivot."""
import json
from pathlib import Path

attempts = Path(__file__).resolve().parents[2]
receipt = json.loads(next(attempts.glob("attempt_0219*/work/frontier.json")).read_text())["caps"][0]
rows = [tuple(map(int, line.split()))
        for line in next(attempts.glob("attempt_0224*/work/selected448.txt")).read_text().splitlines()]
assert len(set(rows)) == len(rows) == receipt["surviving_rows"] == 21
assert {(row[11], row[12]) for row in rows} == {(20, 10)}

for cap, col in ((16, 11), (25, 12)):
    for pivot_above in (False, True):
        if cap == 25 and pivot_above:
            continue
        suffix_floor = 35 - cap + int(pivot_above)
        for recovery_rank in range(3):
            viable = sum(row[col] >= suffix_floor + recovery_rank for row in rows)
            print(f"cap={cap} pivot_above={pivot_above} needed_rank={recovery_rank}"
                  f" survivors={viable}/{len(rows)}")

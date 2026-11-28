"""Apply the suffix floor plus a disjoint pre-pivot read to the frozen count rows."""
import json
from collections import Counter
from pathlib import Path

attempts = Path(__file__).resolve().parents[2]
frontier = next(attempts.glob('attempt_0219*/work/frontier.json'))
selected = next(attempts.glob('attempt_0224*/work/selected448.txt'))
rows = [tuple(map(int, line.split())) for line in selected.read_text().splitlines()]
metadata = json.loads(frontier.read_text())["caps"][0]
assert metadata["cap"] == 448 and len(rows) == metadata["surviving_rows"]
for cap, col in ((16, 11), (25, 12)):
    print(f"Address cap {cap}: {dict(Counter(row[col] for row in rows))}")
    for charge in (0, 1):
        count = sum(row[col] >= 35 - cap + charge for row in rows)
        print(f"  pre-pivot recovery charges {charge}: {count}/{len(rows)}")

"""Measure the paired-read condition on the existing native cap-448 rows."""
from pathlib import Path

source = next(Path("..").glob("attempt_0250_*/work/minimum-rows.log"))
rows = [tuple(map(int, line.split())) for line in source.read_text().splitlines()[4:]]
assert len(rows) == 21 and all(row[11:13] == (20, 10) for row in rows)
for paid_pairs in (0, 1):
    survivors = sum(35 + paid_pairs <= 25 + row[12] for row in rows)
    print(f"paired gates >= {paid_pairs}: {survivors}/{len(rows)} rows")

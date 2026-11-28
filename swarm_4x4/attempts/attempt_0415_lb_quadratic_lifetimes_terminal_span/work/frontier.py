"""Check the conditional eleven-read screen on the recorded cap-448 rows."""
from pathlib import Path

source = next(Path("..").glob("attempt_0250_*/work/minimum-rows.log"))
rows = [tuple(map(int, line.split())) for line in source.read_text().splitlines()[4:]]
assert len(rows) == 21 and all(row[11:13] == (20,10) for row in rows)
for floor in (10,11):
    print("cap 448, R25 >=", floor, ":", sum(row[12] >= floor for row in rows), "survivors")

import runpy
from pathlib import Path

prior = next(Path(__file__).resolve().parents[2].glob("attempt_0286*/work/probe.py"))
model = runpy.run_path(str(prior))
rows, check = model["rows"], model["check"]
for floor in range(3):
    witnesses = [check(row, True, high_exit_min=floor) for row in rows]
    print(f"high exit floor {floor}: {sum(w is not None for w in witnesses)}/{len(rows)}")
print("rows with at most one high exit:", sum(1 for row in rows if (w := check(row, True)) is not None and w[-1]["exit"] <= 1))

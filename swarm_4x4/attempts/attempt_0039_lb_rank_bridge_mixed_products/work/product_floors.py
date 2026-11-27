"""Re-run attempt 0032's integer probe with additional product floors."""
from pathlib import Path
import os
import sys

base = next(Path(__file__).resolve().parents[2].glob("attempt_0032*"))
source = (base / "work" / "probe.py").read_text()
model, output = source.split("m.minimize(sum(N+M+Q+E))", 1)
os.environ.update(GENERAL="1", SLACK="1", CHEAP="4")
for floor in (30, 32, 33, 38, 39, 40, 41, 42):
    print(f"floor={floor}", flush=True)
    exec(model + f"m.add(P >= {floor})\nm.minimize(sum(N+M+Q+E))" + output,
         {"__name__": "__main__"})

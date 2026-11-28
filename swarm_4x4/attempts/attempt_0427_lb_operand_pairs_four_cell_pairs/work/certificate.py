"""Generate the small arithmetic certificate from both archived row projections."""
from component_probe import ATTEMPTS, directions, read_rows
from pathlib import Path

root = Path(__file__).resolve().parents[1]
rows = read_rows()
latest = next(ATTEMPTS.glob("attempt_0417_*/work/rows448.txt"))
rows += [tuple(map(int, line.split())) for line in latest.read_text().splitlines()]
# Monotonicity in D reduces each arithmetic case to its smallest permitted D.
cases = sorted({(r[7], ds.start, 4+r[4]+r[1]+r[-1])
                for r in rows if (ds := directions(r))})
assert all(30*s+26*p < 1920+22*d for p, d, s in cases)
print(len(cases), min(1920+22*d-30*s-26*p for p,d,s in cases))
tuples = ",\n".join("  " + ", ".join(f"({p}, {d}, {s})" for p,d,s in cases[i:i+5])
                     for i in range(0, len(cases), 5))
template = (root / "work/ComponentArithmetic.template").read_text()
(root / "candidate/lean/Matmul4x4/Proofs/CancellationComponentArithmetic.lean").write_text(
    template.replace("CASE_LIST", tuples))

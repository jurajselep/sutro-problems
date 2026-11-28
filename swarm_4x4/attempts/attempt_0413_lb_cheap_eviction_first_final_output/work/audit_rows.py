"""Check the retained shared-cut witness counts independently of CP-SAT."""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
reports = json.loads((root / "witnesses.json").read_text())
assert len(reports) == len({tuple(report["row"]) for report in reports}) == 21
cases = 0
for report in reports:
    row = report["row"]
    for exits in (0, 1):
        for pivot in range(4):
            witness = report["cases"][str(exits)]["typed_pivot_bands"][str(pivot)]
            def field(name, band):
                return witness[f"{name}_{band}"]
            z = [field("quad_resident", b) for b in range(5)]
            x = [field("pivot_sources", b) for b in range(5)]
            p = [field("final", b) for b in range(5)]
            assert p[4] == exits and sum(p) + sum(z) >= 3 and sum(x) == 2
            assert sum(field("quad", b) for b in range(1, 5)) == row[5]
            for b, cap in enumerate((4, 5, 7, 9, 10)):
                assert p[b] + z[b] + x[b] <= cap
                assert field("quad_pre", b) + z[b] + int(b == pivot) <= field("quad", b)
            assert sum((p[b] + z[b] + x[b]) for b in (0, 1)) <= 9
            cases += 1
print(f"Verified both band capacities and all quadratic charges in {cases} witnesses.")

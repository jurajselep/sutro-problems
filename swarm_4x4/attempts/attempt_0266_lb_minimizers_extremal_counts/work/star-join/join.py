"""Apply the shared-tag integer sieve only to families with feasible version rows."""
import json
from collections import Counter
from pathlib import Path

from census import candidates, cut, solve

work = Path(__file__).resolve().parents[1]
version_rows = json.loads((work / "version_join.json").read_text())
families = {(f[0], f[2], f[1]) for record in version_rows
            if isinstance(record["joined"], dict) for f in [record["family"]]}
out = {}
for family in sorted(families):
    counts = Counter()
    for profile in candidates([family]):
        if not cut(profile):
            counts["weighted cut"] += 1
            continue
        status, witness = solve(profile, sec=3)
        counts[status] += 1
        if witness:
            print("positive", family, profile, witness, flush=True)
    print(family, dict(counts), flush=True)
    out[family] = counts
remaining = sum(bool(out[(p,d,c)]["OPTIMAL"] + out[(p,d,c)]["FEASIBLE"] +
                     out[(p,d,c)]["UNKNOWN"])
                for row in version_rows if isinstance(row["joined"], dict)
                for p,c,d in [row["family"]])
print("Combined surviving rows, including any unknowns:", remaining)

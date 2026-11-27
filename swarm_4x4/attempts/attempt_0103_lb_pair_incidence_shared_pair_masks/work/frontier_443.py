"""Intersect the proposed parity exclusions with every snapshot-100 count tuple."""
from collections import Counter
from pathlib import Path
import subprocess

scanner = Path(__file__).resolve().parents[3] / "scripts/extremal-scan"
for cap in (443, 444):
    rows = subprocess.check_output([scanner, "joint-reserve", "cases", str(cap), "--rank-loss"], text=True)
    removed = 0
    remaining = Counter()
    for row in rows.splitlines():
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, cancels = map(int, row.split())
        lower = 120 - 2 * p
        upper = min((n0 + m4 + 36 + 2 * cancels) // 2, 4 + m4 + n1 + cancels,
                    r9 + c + n1 + cancels - 22)
        if c == 0 and lower == upper and (p, upper) in {(35, 50), (36, 48)}:
            removed += 1
        else:
            remaining[c, p, lower, upper] += 1
    print(f"Cap {cap}: {removed} conditional exclusions, {remaining.total()} remaining")
    if cap == 443:
        print("Remaining (frequent originals, product slots, lower D, upper D):", dict(remaining))

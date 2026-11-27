"""Check the extra cut on the native projections using the remaining budget."""
from pathlib import Path

work = Path(__file__).resolve().parent
for cap in range(429, 433):
    count = 0
    for row in (work / f"rust-{cap}.txt").read_text().splitlines():
        c, p, n4, m4, q4, t0, _ = map(int, row.split())
        n0_max = t0 - max(2*p + 64, 3*p + 32)
        n1 = max(31 - c, 0)
        q1 = max(32, (p + 33) // 2)
        e4 = max(12, 13 - q4)
        r9_max = cap - 58 - (n1 + p + q1 + n4 + m4 + q4 + t0 + e4)
        m9_max = min(m4, r9_max - max(23 - c, 0) - 7)
        if (528 + 5*c <= 2*t0 + 2*m9_max + 4*p
                or 398 + 5*c <= 2*n0_max + 2*m9_max + 8*p):
            count += 1
    print(cap, count)

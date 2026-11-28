"""Restore actual quadratic reads, exits, and distinct crossing forms."""
from collections import Counter
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
SCAN = HERE / "projected"
FLAGS = ["--exact-tier-one", "--arrival", "--operand-charge", "--copy-charge"]


def split_rows(cap):
    result = subprocess.run([SCAN, "count", str(cap), *FLAGS],
                            capture_output=True, text=True, check=True)
    rows = [tuple(map(int, line.split())) for line in result.stderr.splitlines()]
    assert len(rows) == int(result.stdout)
    for c, p, n4, m4, min_q4, t0, cover9 in rows:
        row = c, p, n4, m4, t0
        q1 = max(32, (p + 33) // 2)
        for q4 in range(min_q4, cap + 1):
            for e4 in range(12, 17):
                if q4 + e4 < 13:
                    continue
                remaining = cap - (58 + max(31 - c, 0) + p + q1 + n4 + m4 + t0 + q4 + e4)
                needed9 = max(34, max(23 - c, 0) + 7 + max(0, cover9 - t0))
                if remaining < needed9:
                    continue
                for s in range(q4 + 1):
                    # The accepted overlap argument uses the suffix spend itself.
                    floor = {0: 96, 1: 95, 2: 92}.get(s, 0)
                    if 3 * n4 + m4 < floor:
                        continue
                    yield (row, q4, e4, s, q1, remaining - needed9)


if __name__ == "__main__":
    for cap in (432, 433, 434):
        rows = list(split_rows(cap))
        print(cap, len({r for r, *_ in rows}), len(rows))
        for limit in (0, 1, 2, 3):
            survivors = {r for r, q, e, d, *_ in rows if d <= limit}
            print(f"distinct carry <= {limit}: {len(survivors)}")
        if cap == 433:
            distinct = {row: min(d for r, q, e, d, *_ in rows if r == row)
                        for row, *_ in rows}
            print("Minimum distinct carried pairs per row", dict(sorted(Counter(distinct.values()).items())))
            print("Q4=2, both reads supply same pair:",
                  len({r for r, q, e, d, *_ in rows if q == 2 and d <= 1}))

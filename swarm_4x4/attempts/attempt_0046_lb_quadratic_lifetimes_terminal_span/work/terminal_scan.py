"""Refine the cached scan's projected rows by restoring Q4, E4 and the suffix Q4."""
import collections
import pathlib
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[3]
SCAN = ROOT / "scripts" / "extremal-scan"


def refinements(cap):
    result = subprocess.check_output(
        [SCAN, "cases", str(cap), "--exact-tier-one", "--arrival", "--operand-charge"],
        text=True,
    )
    for line in result.splitlines():
        row = tuple(map(int, line.split()))
        c, p, n4, m4, min_q, t0, _ = row
        remaining = cap - (104 + max(31 - c, 0) + p + max(32, (p + 33) // 2)
                           + n4 + m4 + t0)
        for q4 in range(min_q, remaining + 1):
            for e4 in range(max(12, 13 - q4), min(16, 12 + remaining - q4) + 1):
                for suffix_q4 in range(q4 + 1):
                    if suffix_q4 <= 2 and 3 * n4 + m4 + 2 * suffix_q4 < 96:
                        continue
                    yield row, q4, e4, suffix_q4


for cap in (429, 430, 431):
    cases = list(refinements(cap))
    print(cap, "projected rows:", len({row for row, *_ in cases}))
    print("  (Q4,E4,Q4 suffix) counts:",
          dict(sorted(collections.Counter((q, e, s) for _, q, e, s in cases).items())))
    print("  Q4>=1:", len({row for row, q, _, _ in cases if q >= 1}))
    print("  E4+Q4>=14:", len({row for row, q, e, _ in cases if e + q >= 14}))
    print("  suffix Q4=0:", len({row for row, _, _, s in cases if s == 0}))
    copy_rows = set()
    for row, q, e, _ in cases:
        c, p, n4, m4, _, t0, _ = row
        lower = 92 + max(31 - c, 0) + p + max(32, (p + 33) // 2) + n4 + m4 + t0 + q + e
        if q >= 1 and lower + 1 <= cap:
            copy_rows.add(row)
    print("  rows with a Q4 copy after charging +1 at tier one:", len(copy_rows))
    if cap == 430:
        for row, q, e, s in cases:
            print(" ", *row, "actual", q, e, s)

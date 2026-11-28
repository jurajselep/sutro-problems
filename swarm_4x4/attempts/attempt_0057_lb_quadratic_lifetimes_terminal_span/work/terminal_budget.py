"""Restore actual quadratic reads, exits, and terminal-side split."""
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
                    if s <= 2 and 3 * n4 + m4 + 2 * s < 96:
                        continue
                    yield (row, q4, e4, s, q1, remaining - needed9)


if __name__ == "__main__":
    for cap in (432, 433, 434):
        rows = list(split_rows(cap))
        print(cap, len({r for r, *_ in rows}), len(rows))
        print("P", dict(sorted(Counter(r[1] for r, *_ in rows).items())))
        print("(Q4,E4,Q4_suffix)", dict(sorted(Counter((q,e,s) for _,q,e,s,*_ in rows).items())))
        for name, pred in [
            ("one read on each side whenever there is any read", lambda q,e,s: q == 0 or 0 < s < q),
            ("at least two total", lambda q,e,s: q >= 2),
            ("at least two in suffix", lambda q,e,s: s >= 2),
            ("one in prefix and two in suffix", lambda q,e,s: q-s >= 1 and s >= 2),
            ("one above-four read and all exits cheap as possible", lambda q,e,s: q == 1 and e == 12),
            ("sole above-four read in suffix", lambda q,e,s: q == s == 1),
        ]:
            print(name, len({r for r,q,e,s,*_ in rows if pred(q,e,s)}))
        if cap == 433:
            for r, q, e, s, q1, slack in rows:
                print(*r, "|", q, e, s, q1, slack)

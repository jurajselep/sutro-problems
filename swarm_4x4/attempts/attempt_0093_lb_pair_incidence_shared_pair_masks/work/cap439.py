"""Replay the saturation slice of the joint cap-439 projection."""
from collections import Counter
from pathlib import Path
from subprocess import check_output

root = Path(__file__).resolve().parents[3]
scan = root / "scripts" / "extremal-scan"
rows = check_output([scan, "joint-reserve", "cases", "439"], text=True).splitlines()
pairs = Counter()
for row in rows:
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, row.split())
    assert c == 0
    lo = 120 - 2*p
    hi = min((n0+m4+36+2*d)//2, 4+m4+n1+d, r9+c+n1+d-22)
    assert lo == hi
    assert p + hi < 85
    pairs[p, hi] += 1
assert pairs == {(36, 48): 4, (37, 46): 1, (38, 44): 5}
print(f"{len(rows)} projected rows, all excluded by the strict saturated cut: {dict(pairs)}")

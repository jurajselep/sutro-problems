"""Check whether available scalar inequalities separate the cap-443 frontier."""
from collections import Counter
from pathlib import Path

counts = Counter()
read_pairs = Counter()
for line in Path(__file__).with_name("rows443").read_text().splitlines():
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, line.split())
    hall_four = 264 <= 2 * (m4 + n0 + d) + 4 * p
    hall_nine = 316 <= 2 * (r9 + c + n0 + d) + 4 * p
    two_cuts = q4 > 2 or (43, 42, 39)[q4] <= n4 + m4
    if not (hall_four and hall_nine and two_cuts and r25 >= 10):
        continue
    counts["frontier"] += 1
    read_pairs[r16, r25] += 1
    counts["rounded attempt 86"] += 393 <= c + n0 + q4 + t0 + 2*p + e4 + 2*r9
    counts["terminal attempt 85"] += e4+q4 >= 14 or m4 >= 3
    counts["Hall16"] += 274 <= 2*(r16+c+n0+d) + 4*p
    counts["Hall25"] += 236 <= 2*(r25+c+n0+d) + 4*p
print(dict(counts))
print("Above-16 and above-25 read pairs:", dict(read_pairs))

"""Replay the suffix-rank read budget on the merged projection."""
from pathlib import Path

for cap in (440, 441, 442, 443):
    survivors = 0
    rank_survivors = 0
    for line in Path(__file__).with_name(f"rows{cap}").read_text().splitlines():
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, line.split())
        hall_four = 264 <= 2 * (m4 + n0 + d) + 4 * p
        hall_nine = 316 <= 2 * (r9 + c + n0 + d) + 4 * p
        two_cuts = q4 > 2 or (43, 42, 39)[q4] <= n4 + m4
        if hall_four and hall_nine and two_cuts:
            survivors += 1
            rank_survivors += r25 >= 10
    print(f"cap {cap}: {survivors} before suffix rank, {rank_survivors} after")

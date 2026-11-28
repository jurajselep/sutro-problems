"""Replay the two kernel-checked scalar constraints on the joint integer rows."""
from pathlib import Path

for cap in (439, 440, 441):
    counts = dict(base=0, hall=0, two_cuts=0, conjunction=0, hall_and_nine=0, cuts_and_nine=0, all_three=0)
    for line in Path(__file__).with_name(f"rows{cap}").read_text().splitlines():
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, line.split())
        hall = 264 <= 2 * (m4 + n0 + d) + 4 * p
        two_cuts = q4 > 2 or (43, 42, 39)[q4] <= n4 + m4
        hall_nine = 316 <= 2 * (r9 + c + n0 + d) + 4 * p
        counts["base"] += 1
        counts["hall"] += hall
        counts["two_cuts"] += two_cuts
        counts["conjunction"] += hall and two_cuts
        counts["hall_and_nine"] += hall and hall_nine
        counts["cuts_and_nine"] += two_cuts and hall_nine
        counts["all_three"] += hall and two_cuts and hall_nine
        if cap == 440 and hall and two_cuts:
            print("parent intersection row:", line, "nine-cell Hall slack:",
                  2 * (r9 + c + n0 + d) + 4 * p - 316)
    print(cap, counts)

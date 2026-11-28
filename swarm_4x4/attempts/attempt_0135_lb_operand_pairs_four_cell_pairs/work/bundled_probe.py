"""Replay the cancellation-instruction supply bound on the frozen frontier."""
from pathlib import Path
from hall_probe import graph, match


rows = Path(__file__).with_name("rows443.txt").read_text().splitlines()
survivors = []
four_only = []
for index, line in enumerate(rows, 1):
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = map(int, line.split())
    # Two quadratic source occurrences per supplying cancellation. The full
    # tier-zero reserve simultaneously protects the essential and high-rank reads.
    remaining = t0 - n0 - 3 * p - 32
    event_cap = remaining // 2
    minimum_direction_count = 120 + (5 * c + 3) // 4 - 2 * p
    m9 = r9 + c - 31
    best = None
    for clean in range(33):
        distinct = max(minimum_direction_count, 120 + (5 * clean + 3) // 4 - 2 * p)
        deficit, cut = match(graph(n0, n1, m4, event_cap, distinct, clean, True))
        key = (deficit, clean, cut)
        if best is None or deficit < best[0]:
            best = key
        if deficit == 0:
            break
    if best[0] == 0:
        four_only.append(index)
    # Independent rounded combined covers at each threshold.
    combined = (2 * minimum_direction_count <= n0 + m4 + 36 + remaining
                and 2 * minimum_direction_count <= n0 + m9 + 41 + remaining)
    # Same tier-nine cover must also accommodate all missed-by-ADD/SUB directions.
    tier9 = any(2 * (120 + (5 * max(c, clean) + 3) // 4 - 2 * p) + 32 - clean
                <= 2 * (9 + m9 + n0) + remaining for clean in range(33))
    if best[0] == 0 and combined and tier9:
        survivors.append(index)
        assert (p, remaining, n0 + m9) == (36, 0, 55)
    print(f"{index:2}  P={p}  cancel-cap={event_cap}  four-deficit={best[0]}"
          f"  combined={combined}  nine={tier9}")
print("Four-cell matching survivors:", four_only)
print("Survivors with simultaneous combined and nine-cell checks:", survivors)

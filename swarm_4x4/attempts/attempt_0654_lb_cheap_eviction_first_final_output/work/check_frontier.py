import argparse
from collections import Counter
import json
from pathlib import Path
from time import perf_counter

parser = argparse.ArgumentParser()
parser.add_argument("rows", type=Path)
args = parser.parse_args()
setup = perf_counter()
rows = [tuple(map(int, line.split())) for line in args.rows.read_text().splitlines()]
setup = perf_counter() - setup

start = perf_counter()
saturated = Counter()
prefix_slack = Counter()
survivors = 0
for row in rows:
    _, _, n1, n4, m4, q4, t0, products, q1, e4, r9, r16, r25, *_ = row
    shallow = t0 + n1 + products + q1 + n4 + m4 + q4 + e4 + r9
    assert shallow + 31 + r16 + r25 == 450
    thresholds = (t0 + 16, n1 + products + q1 + 15,
                  n4 + m4 + q4 + e4, r9, r16, r25, 0)
    tier_reads = tuple(a-b for a,b in zip(thresholds, thresholds[1:]))
    assert all(x >= 0 for x in tier_reads)
    # At equality, all 25 cheap addresses must be in the common cut.
    # The other ten fit in the sixth tier's eleven cells.
    cut = (1, 3, 5, 7, 9, 10)
    free = tuple(a-b for a,b in zip(tier_reads, cut))
    if min(free) < 0:
        saturated["insufficient tier inventory"] += 1
        continue
    assert sum(tier_reads[4:]) == 20 and sum(cut[4:]) == 19
    saturated[(r16,r25)] += 1
    prefix_slack[free[4:]] += 1
    survivors += 1
elapsed = perf_counter() - start
print(json.dumps(dict(rows=len(rows), distinct_rows=len(set(rows)), survivors=survivors,
                      tiers={str(k):v for k,v in saturated.items()},
                      residual_above_16={str(k):v for k,v in prefix_slack.items()},
                      setup_seconds=setup, seconds=elapsed,
                      rows_per_second=len(rows)/elapsed)))

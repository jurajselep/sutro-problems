"""Replay the cap-443 projection and test its necessary source-count consequence."""
from collections import Counter
from pathlib import Path
from subprocess import check_output

swarm = Path(__file__).resolve().parents[3]
raw = check_output(
    [swarm / 'scripts/extremal-scan', 'joint-reserve', 'cases', '443', '--hall-cover'],
    text=True,
)
rows = []
for line in raw.splitlines():
    row = tuple(map(int, line.split()))
    c, n0, n1, n4, m4, q4, t0, prod, q1, exits4, r9, r16, r25, cancels = row
    nine_cell_hall = 316 <= 2 * (r9 + c + n0 + cancels) + 4 * prod
    final_writes = q4 > 2 or n4 + m4 >= (43, 42, 39)[q4]
    if r25 >= 10 and nine_cell_hall and final_writes:
        rows.append(row)

# At least 7 of 32 original addresses exceed 25. Each must be read once at
# equality. The four-use inequality makes that read a nonmultiplication read.
# The trace theorem requires distinct instructions for those 7 occurrences.
# In the count-only relaxation one can designate seven separate instructions,
# each with one such source. The rows contain no co-read labels.
survivors = [row for row in rows if row[3] >= 7]
assert len(rows) == len(survivors) == 23
print('cap 443 rows:', len(rows))
print('rows passing the mandatory seven nonmultiplication source occurrences:', len(survivors))
print('N4 range:', min(r[3] for r in rows), max(r[3] for r in rows))
print('essential-product counts:', sorted(Counter(r[7] for r in rows).items()))
print('R25 counts:', sorted(Counter(r[12] for r in rows).items()))

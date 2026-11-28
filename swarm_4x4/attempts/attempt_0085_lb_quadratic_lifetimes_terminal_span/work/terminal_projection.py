"""Check whether the terminal quotient implication excludes count rows."""
from pathlib import Path
import sys

attempts = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(attempts.glob('attempt_0073*/work'))))
from joint_probe import enumerate_rows

rows = enumerate_rows(438, strengthen=True)
required = [row for row in rows if row[5] + row[9] < 14]
# One above-four source in each of the last three products satisfies the
# terminal restriction. Other source reads can be assigned to the prefix.
survivors = [row for row in rows if row[5] + row[9] >= 14 or row[4] >= 3]
assert len(required) == 13 and len(survivors) == 14
print(f'{len(required)} require one expensive operand in each final-three product')
print(f'{len(survivors)} survive; minimum M4 on restricted rows is {min(row[4] for row in required)}')

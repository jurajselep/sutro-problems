"""Replay the projected cap-440 rows and recover the operand-count slice."""
from collections import Counter
from pathlib import Path
from runpy import run_path
from subprocess import check_output

root = Path(__file__).resolve().parents[3]
native = check_output(
    [root / "scripts/extremal-scan", "joint-reserve", "cases", "440", "--hall-cover"],
    text=True,
)
rows = {tuple(map(int, line.split())) for line in native.splitlines()}
reference = next(root.glob("attempts/attempt_0080_*/work/joint_439.py"))
all_rows = run_path(str(reference))["enumerate_rows"](440, True)
assert rows == {
    row for row in all_rows
    if 264 <= 2 * (row[4] + row[1] + row[13]) + 4 * row[7]
}

pairs = Counter()
for row in rows:
    c, n0, n1, _, m4, _, _, p, _, _, r9, _, _, cancels = row
    lower = 120 - 2 * p
    upper = min(
        (n0 + m4 + 36 + 2 * cancels) // 2,
        4 + m4 + n1 + cancels,
        r9 + c + n1 + cancels - 22,
    )
    assert c == 0 and lower == upper
    pairs[p, upper] += 1

assert pairs == {(35, 50): 8, (36, 48): 33}
print(f"{len(rows)} Hall rows, CP-SAT agrees with Rust: {dict(sorted(pairs.items()))}")

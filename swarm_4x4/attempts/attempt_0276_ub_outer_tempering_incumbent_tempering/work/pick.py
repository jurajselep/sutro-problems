"""Canonically score scratch witnesses and install a strict improvement."""
from pathlib import Path

import matmul

candidate = Path('candidate/best_4x4.ir')
incumbent = matmul.score_4x4(candidate.read_text())
witnesses = sorted(
    (matmul.score_4x4(path.read_text()), path)
    for path in Path('work').glob('*.ir')
)
for score, path in witnesses:
    print(score, path)
if witnesses and witnesses[0][0] < incumbent:
    score, path = witnesses[0]
    candidate.write_bytes(path.read_bytes())
    assert matmul.score_4x4(candidate.read_text()) == score
    print(f'Installed {path} at {score}')

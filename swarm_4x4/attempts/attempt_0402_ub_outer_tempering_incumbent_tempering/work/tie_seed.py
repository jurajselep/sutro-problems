from pathlib import Path

import matmul

lines = Path('work/control.ir').read_text().splitlines()
for i in (80, 96, 109, 128, 134):
    lines[i + 1], lines[i + 2] = lines[i + 2], lines[i + 1]
witness = '\n'.join(lines) + '\n'
assert matmul.score_4x4(witness) == 665
Path('work/composite-tie.ir').write_text(witness)

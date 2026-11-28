#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
ulimit -c 0
python=../../.venv/bin/python
"$python" work/rank_components.py candidate/best_4x4.ir > work/probe.log
"$python" work/rank_ports.py candidate/best_4x4.ir > work/ports.log
"$python" work/rank_ports.py ../attempt_0056_*/work/mixed_control.ir \
  ../attempt_0112_*/work/best_r25.ir ../attempt_0250_*/work/cancel_live_carries.ir \
  ../attempt_0251_*/work/mixed665_best.ir > work/controls.log
"$python" work/one_cell_probe.py candidate/best_4x4.ir \
  ../attempt_0112_*/work/best_r25.ir ../attempt_0250_*/work/cancel_live_carries.ir \
  --control-dir work > work/one-cell.log
"$python" - <<'PY' > work/frontier-filter.log
from collections import Counter
from pathlib import Path
report = next(Path('..').glob('attempt_0250_*/work/minimum-rows.log'))
rows = [tuple(map(int, line.split())) for line in report.read_text().splitlines()[4:]]
assert len(rows) == 21 and Counter(r[5] for r in rows) == {1: 3, 2: 14, 3: 4}
for floor in (1, 2, 3, 4):
    print(f'Conditional Q4 >= {floor}: {sum(r[5] >= floor for r in rows)}/21 survive')
PY
bash work/check.sh > work/lean.log

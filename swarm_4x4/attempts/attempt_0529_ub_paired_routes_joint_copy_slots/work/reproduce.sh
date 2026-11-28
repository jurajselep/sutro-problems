#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
../../.venv/bin/python work/audit.py
../../.venv/bin/python - <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, 'work')
from audit import replay, ea
traces, expected = replay(Path('work/walk.recipe'))
trace, = traces
addresses, score, exact = ea.solve_tier_exact(trace, max_tier=8, time_limit=10)
assert exact and score == expected
Path('work/reproduced.ir').write_text(ea.emit_ir_from_ssa(trace, addresses))
PY
cmp work/reproduced.ir candidate/best_4x4.ir
bash work/check.sh candidate/best_4x4.ir work/check_final

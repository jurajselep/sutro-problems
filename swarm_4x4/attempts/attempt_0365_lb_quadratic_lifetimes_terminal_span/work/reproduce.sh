#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python3 - <<'PY'
from pathlib import Path
source = next(Path('..').glob('attempt_0351*/work/low_cancelled.ir'))
code = source.read_text()
code = code.replace('mul 129,1,2\n', 'mul 129,1,2\ncopy 131,129\n', 1)
code = code.replace(',129\n', ',131\n').replace('copy 131,131\n', 'copy 131,129\n')
code = code.replace('mul 15,5,2\n', 'mul 15,5,2\nmul 15,5,2\n', 1)
Path('work/copied_recomputed.ir').write_text(code)
PY
python3 work/two_dual_flow.py candidate/best_4x4.ir ../attempt_0351*/work/*.ir \
  ../attempt_0303*/work/*.ir work/copied_recomputed.ir
bash work/check.sh gate

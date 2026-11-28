#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python3 - <<'PY'
from pathlib import Path
witness = Path('candidate/best_4x4.ir').read_text()
witness = witness.replace('mul 15,1,7\n', 'mul 15,1,7\ncopy 100,15\nmul 101,1,7\n', 1)
witness = witness.replace('add 8,15,1\n', 'add 8,100,1\n', 1)
Path('work/copied_dead_recomputed.ir').write_text(witness)
PY
python3 work/last_producer.py candidate/best_4x4.ir ../attempt_0351*/work/*.ir \
  ../attempt_0303*/work/*.ir ../attempt_0365*/work/copied_recomputed.ir \
  work/copied_dead_recomputed.ir
python3 ../attempt_0415_lb_quadratic_lifetimes_terminal_span/work/frontier.py
bash work/check.sh gate

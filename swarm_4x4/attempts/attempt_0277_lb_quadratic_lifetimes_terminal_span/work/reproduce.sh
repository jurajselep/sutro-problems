#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH=../../..
python3 -B - <<'PY'
from pathlib import Path

base = next(Path('..').glob('attempt_0264*/work/one_cheap_rank8.ir')).read_text()
old = 'copy 1,49\n'
assert base.count(old) == 1
Path('work/triple.ir').write_text(base.replace(old, old + 'add 62,1,1\nadd 1,1,62\nsub 1,1,62\n'))
PY
python3 -B work/prime_cut.py   candidate/best_4x4.ir   ../attempt_0225*/work/critical_cancellation.ir   ../attempt_0250*/work/*.ir   ../attempt_0264*/work/one_cheap_rank*.ir   ../attempt_0125*/work/best_r25.ir   ../attempt_0159*/work/recompute_copy.ir   ../attempt_0084*/work/sym_*.ir   work/triple.ir
bash work/check.sh
python3 -B work/make_fixture.py
LEAN_PATH="$PWD/work/olean" lean +leanprover/lean4:v4.36.0 work/Fixture.lean

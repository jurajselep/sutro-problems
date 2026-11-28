#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
py=../../.venv/bin/python
"$py" -B work/replay_route.py work/reproduced.ir
cmp work/reproduced.ir candidate/best_4x4.ir
"$py" -B work/fixed_check.py work/reproduced.ir
bash work/check.sh work/reproduced.ir work/check_reproduced

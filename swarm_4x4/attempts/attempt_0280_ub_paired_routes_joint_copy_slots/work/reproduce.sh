#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
../../.venv/bin/python work/double.py > work/reproduced_search.log
cmp work/double.ir candidate/best_4x4.ir
../../.venv/bin/python work/audit.py
bash work/check.sh candidate/best_4x4.ir work/check_reproduced

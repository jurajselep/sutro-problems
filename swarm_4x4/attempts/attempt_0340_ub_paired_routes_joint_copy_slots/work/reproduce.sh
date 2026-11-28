#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
../../.venv/bin/python work/reproduce.py --witness candidate/best_4x4.ir
bash work/check.sh candidate/best_4x4.ir work/check_reproduced

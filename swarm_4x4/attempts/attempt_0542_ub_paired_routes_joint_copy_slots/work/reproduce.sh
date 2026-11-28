#!/bin/bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
../../.venv/bin/python work/audit.py candidate/best_4x4.ir work/selected.recipe
bash work/check.sh candidate/best_4x4.ir work/check_final

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
../../.venv/bin/python work/audit.py candidate/best_4x4.ir work/selected.txt
../../.venv/bin/python work/symbolic.py candidate/best_4x4.ir
bash work/check.sh candidate/best_4x4.ir work/check

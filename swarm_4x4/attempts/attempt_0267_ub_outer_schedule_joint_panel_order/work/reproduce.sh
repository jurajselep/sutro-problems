#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
../../.venv/bin/python work/joint_prices.py --seconds 120 --iterations 39 --label reproduce
cmp work/reproduce_best.ir candidate/best_4x4.ir
../../.venv/bin/python work/measure.py
bash work/verify.sh

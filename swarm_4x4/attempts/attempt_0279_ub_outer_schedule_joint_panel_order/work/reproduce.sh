#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
../../.venv/bin/python work/verify.py proposal 14 --out work/replay.ir
cmp work/replay.ir candidate/best_4x4.ir
bash work/check.sh candidate/best_4x4.ir

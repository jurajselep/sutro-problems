#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
../../.venv/bin/python work/reproduce.py
bash work/check.sh candidate/best_4x4.ir work/replay

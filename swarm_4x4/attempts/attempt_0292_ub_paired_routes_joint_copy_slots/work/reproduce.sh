#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
../../.venv/bin/python work/replay.py ../../attempts/attempt_0255*/candidate/best_4x4.ir \
  work/selected_detail.txt candidate/best_4x4.ir --repartition work/repartition_665.txt
bash work/check.sh candidate/best_4x4.ir work/final_check

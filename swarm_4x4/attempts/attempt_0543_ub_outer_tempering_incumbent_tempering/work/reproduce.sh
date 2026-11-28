#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
../../.venv/bin/python work/weave543.py work/historical665.ir work/reproduced.ir --span 10 --trials 1 --seed 543
cmp work/reproduced.ir candidate/best_4x4.ir
bash work/check.sh candidate/best_4x4.ir

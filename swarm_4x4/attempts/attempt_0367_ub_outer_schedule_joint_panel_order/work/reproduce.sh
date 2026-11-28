#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
other=$(realpath ../attempt_0316_*/candidate/best_4x4.ir)
../../.venv/bin/python work/splice.py --tail "$other" --dedup-alloc --out work/reproduced.ir > work/reproduced.log
cmp work/reproduced.ir candidate/best_4x4.ir
bash work/verify.sh work/reproduced.ir

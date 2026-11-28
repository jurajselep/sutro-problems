#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
p=../../.venv/bin/python
"$p" work/flow.py --anchor work/bridge-anchor.ir --balance 0 --shift 120 119 \
  --highs --pressure --pair-at 8 55 0 5 --seconds 15 --output work/regenerated.ir
cmp candidate/best_4x4.ir work/regenerated.ir
"$p" work/audit.py 0,4,8,12,13 work/control.ir work/regenerated.ir
"$p" work/flow.py --panel 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 \
  --tiers 13 --tight --band 1 --relax --min-cost --target 999 --seconds 12
bash work/verify.sh work/regenerated.ir

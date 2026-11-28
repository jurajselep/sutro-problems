#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
p=../../.venv/bin/python
panel=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
for band in 1 2 3 5 9; do
  "$p" work/flow.py --panel "$panel" --band "$band" --min-cost --relax --target 999 --seconds 14 > "work/reassign-$band.log" 2>&1
done
"$p" work/flow.py --panel "$panel" --band 3 --target 664 --highs --seconds 55 --output work/reassign-mip.ir > work/reassign-mip.log 2>&1

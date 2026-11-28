#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
p=../../.venv/bin/python
panel=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
for band in 1 2 3; do
  "$p" work/flow.py --panel "$panel" --tight --tiers 13 --band "$band" --min-cost --relax --target 999 --seconds 25 > "work/tight-$band.log" 2>&1
done
"$p" work/flow.py --panel "$panel" --tight --band 2 --target 664 --highs --seconds 45 --output work/tight-mip.ir > work/tight-mip.log 2>&1

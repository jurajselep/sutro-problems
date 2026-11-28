#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
p=(../../.venv/bin/python -u work/joint_paths.py)
all=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
for b in 1 3 6; do
    "${p[@]}" --outputs "$all" --band "$b" --fixed-slots --tiers 13 --seconds 18 --price --price-only >"work/price-all-$b.log" 2>&1
done
for case in '0,4,8,12,13' '1,5,9,13' '2,6,10,14' '3,7,11,15' '0,1,2,3' '4,5,6,7' '8,9,10,11' '12,13,14,15' '6,7,10,11' '0,4,7' '8,11,12'; do
    "${p[@]}" --outputs "$case" --band 3 --seconds 10 --price --output "priced-$case.ir" >"work/priced-$case.log" 2>&1
done

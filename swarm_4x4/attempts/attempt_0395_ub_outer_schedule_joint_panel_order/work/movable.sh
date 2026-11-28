#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
all=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
for args in '1 1 13' '1 2 13' '2 1 13' '2 2 8' '3 1 8'; do
    read -r band slots tiers <<< "$args"
    ../../.venv/bin/python -u work/joint_paths.py --outputs "$all" --band "$band" --slots "$slots" --tiers "$tiers" --seconds 20 --price --price-only >"work/movable-$band-$slots-$tiers.log" 2>&1
done

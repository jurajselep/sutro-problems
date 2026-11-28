#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
g++ -std=c++20 -O3 -Wall -Wextra work/tier_forest.cpp -o work/tier_forest.repro
mv work/tier_forest.repro work/tier_forest
../../.venv/bin/python work/tier_forest.py --panel 0,6,10 --width 18000 --cutoff 665 --changed 3 --balanced-mask 1 \
    --seed 184 --weight .4 --prefix reproducible
cmp work/reproducible_best.ir candidate/best_4x4.ir
bash work/verify.sh candidate/best_4x4.ir

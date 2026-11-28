#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
"$py" work/search.py work/control.ir work/islands.ir --lengths 8,11,14 --islands 12 --step 4 --limit 160000 --max-cases 1300 > work/islands.log 2>&1 &
"$py" work/search.py work/control.ir work/islands-in.ir --lengths 8,12 --islands 14 --step 4 --limit 180000 --max-cases 580 --halo -1 --radius 1 --max-moves 3 > work/islands-in.log 2>&1 &
"$py" work/search.py work/control.ir work/islands-para.ir --lengths 10,14,17 --islands 15 --step 4 --limit 145000 --max-cases 650 --cutoff 667 --weight 3 --seed 503 > work/islands-para.log 2>&1 &
"$py" work/search.py work/sliding.ir work/second.ir --lengths 12,17,21,27 --step 2 --limit 180000 --halo -1 --radius 1 --max-moves 3 > work/second.log 2>&1 &
wait

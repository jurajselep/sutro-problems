#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
g++ -std=c++20 -O3 -DPAIR_PATCH work/anneal.cpp -o work/anneal_pair
../../.venv/bin/python work/anneal.py --binary anneal_pair --seed 95 \
  --cycles 10 --steps 200000 --prefix pair_control
../../.venv/bin/python work/balanced_joint.py --seconds 78
cmp work/balanced_joint_665.ir candidate/best_4x4.ir
bash work/verify.sh candidate/best_4x4.ir

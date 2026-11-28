#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
g++ -O3 -std=c++20 -Wall -Wextra work/frontier.cpp -o work/frontier_v4
../../.venv/bin/python work/audit.py
../../.venv/bin/python work/final_metrics.py candidate/best_4x4.ir
bash work/verify.sh candidate/best_4x4.ir

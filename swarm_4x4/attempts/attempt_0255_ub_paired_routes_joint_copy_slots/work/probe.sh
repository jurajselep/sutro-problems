#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for name in slots budget; do
    g++ -std=c++20 -O3 -shared -fPIC "work/$name.cpp" -o "work/${name}7.so" &
done
g++ -std=c++20 -O3 -shared -fPIC work/free_gaps.cpp -o work/free_gaps.so &
wait
../../.venv/bin/python work/budget_master.py work/control.ir all probe --diversify --limit 10000

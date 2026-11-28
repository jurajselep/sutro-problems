#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export SUTRO_REPO="$(realpath ../../..)"
python=../../.venv/bin/python
for solver in window_dp tier_dp priced_dp relaxed_dp; do
    g++ -std=c++20 -O3 "work/$solver.cpp" -o "work/$solver"
done
"$python" work/probe.py work/frozen.ir 7 11 15 --prefix reproduce-physical
"$python" work/tier_probe.py work/frozen.ir 8 12 16 --budget 100000 --prefix reproduce-tier
"$python" -W ignore work/priced_probe.py work/frozen.ir 10 16 22 --budget 150000 --prefix reproduce-priced --stride 2 --band 5
"$python" -W ignore work/relaxed_probe.py work/frozen.ir 12 20 32 --band 6 --prefix reproduce-relaxed
bash work/verify.sh work/reproduce-tier_best.ir

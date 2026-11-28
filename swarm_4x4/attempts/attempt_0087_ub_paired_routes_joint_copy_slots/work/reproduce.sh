#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cd "$(dirname "$0")/.."
py=../../.venv/bin/python
g++ -std=c++20 -O3 -march=native -shared -fPIC work/slots.cpp -o work/slots_rebuild.so
mv work/slots_rebuild.so work/slots.so
source=../attempt_0076_ub_paired_routes_joint_copy_slots/work/best_changed.ir
"$py" work/search.py "$source" near replay_twin --iterations 100 --cutoff 665
bash work/check.sh candidate/best_4x4.ir

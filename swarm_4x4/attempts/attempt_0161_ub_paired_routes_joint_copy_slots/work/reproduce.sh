#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
for module in slots budget; do
    g++ -std=c++20 -O3 -DROUTE_TIERS=7 -shared -fPIC "work/$module.cpp" -o "work/${module}7.so"
done
seed=../attempt_0119_ub_paired_routes_joint_copy_slots/work/panel_relay.ir
"$py" work/budget_master.py "$seed" all reproduce_panel --diversify --limit 20000 \
    --dual work/panelmix_dual.npy
bash ../attempt_0060_ub_paired_routes_joint_copy_slots/work/check_witness.sh candidate/best_4x4.ir
g++ -std=c++20 -O3 -shared -fPIC work/free_gaps.cpp -o work/free_gaps.so
"$py" work/free_gap_replay.py candidate/best_4x4.ir --replay-calibrated --crosscheck

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
g++ -std=c++20 -O3 -shared -fPIC work/slots.cpp -o work/slots7.so
g++ -std=c++20 -O3 -shared -fPIC work/budget.cpp -o work/budget7.so
g++ -std=c++20 -O3 -shared -fPIC work/free_gaps.cpp -o work/free_gaps.so
"$py" work/capture_frontier.py
"$py" work/third_fork.py
cmp work/third_31_budget_665.ir candidate/best_4x4.ir
"$py" work/audit_routes.py work/control.ir candidate/best_4x4.ir
"$py" work/swapped_replay.py candidate/best_4x4.ir --replay-calibrated --crosscheck \
    --prices=../attempt_0255_ub_paired_routes_joint_copy_slots/work/free_gap_calibrated.npz
bash work/check_witness.sh candidate/best_4x4.ir

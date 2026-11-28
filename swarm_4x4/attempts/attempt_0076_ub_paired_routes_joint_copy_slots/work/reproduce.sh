#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cd "$(dirname "$0")/.."
py=../../.venv/bin/python
g++ -std=c++20 -O3 work/replicas.cpp -o work/replicas
"$py" work/scan.py pack work/frozen.ir work/twin.ir work/focus4_alloc105_665.ir
"$py" work/learn.py replay.duals work/twin.ir work/frozen.ir work/focus3_alloc18_667.ir work/focus2_alloc39_666.ir
work/replicas work/twin.in work/replay.duals 0 665999 76 3 >work/replay_compound.dat 2>work/replay_compound.log
NEAR=1 "$py" work/scan.py work/twin.ir work/replay_compound.dat 320 >work/replay_compound_alloc.log
bash ../attempt_0069_ub_paired_routes_joint_copy_slots/work/check_witness.sh work/best_changed.ir

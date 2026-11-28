#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
py=../../.venv/bin/python
"$py" work/dual_check.py
"$py" work/replica_flow.py --trim --pack --all-roots --safe-slots --width 7 \
    --seconds 50 --objective useful --output work/reproduced.ir
cmp work/reproduced.ir candidate/best_4x4.ir
check=(bash ../../attempts/attempt_0094_ub_paired_routes_joint_copy_slots/work/check.sh)
"${check[@]}" work/control.ir work/replay_control
"${check[@]}" candidate/best_4x4.ir work/replay_candidate

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python=../../.venv/bin/python
"$python" work/pinned_fork.py --roots 7 28 30 --forks 30 --window 75 106 --width 4 \
    --cap 665 --seconds 10 --minimize-copies --output work/reproduced.ir
cmp work/reproduced.ir candidate/best_4x4.ir
"$python" work/pinned_fork.py --roots 7 28 30 --window 75 106 --width 4 \
    --cap 664 --seconds 6 --output work/cap664.ir
"$python" work/audit.py work/control.ir candidate/best_4x4.ir
bash work/check.sh work/control.ir work/check_control
bash work/check.sh candidate/best_4x4.ir work/check_candidate
"$python" work/verify_prices.py
prior=../../attempts/attempt_0060_ub_paired_routes_joint_copy_slots/work
"$python" work/audit.py work/control.ir "$prior/frozen.ir"
"$python" "$prior/replay_masks.py"

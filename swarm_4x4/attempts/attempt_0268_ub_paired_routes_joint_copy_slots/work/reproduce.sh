#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python=../../.venv/bin/python
prior=../attempt_0185_ub_paired_routes_joint_copy_slots/work
"$python" "$prior/dual_check.py" --output work/dual_replay.json
cmp work/dual_replay.json work/dual.json
mapfile -t roots < <(seq 0 31)
"$python" work/slot_tables.py --dual work/dual_replay.json --roots "${roots[@]}" \
    --safe-slots --width 7 --recolor --require 7 --useful --objective charge \
    --seconds 45 --output work/reproduced.ir
cmp work/reproduced.ir candidate/best_4x4.ir
"$python" work/audit.py work/control.ir work/reproduced.ir
bash work/check.sh

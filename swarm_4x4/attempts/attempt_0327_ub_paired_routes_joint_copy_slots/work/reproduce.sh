#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
"$python" work/replica_intervals.py --roots 29 30 31 --forks 29 30 \
    --minimize-copies --seconds 12 --output work/reproduced.ir
cmp work/reproduced.ir candidate/best_4x4.ir
"$python" work/audit.py work/control.ir work/reproduced.ir candidate/best_4x4.ir
bash work/check.sh work/control.ir work/check_control
bash work/check.sh candidate/best_4x4.ir work/check_candidate

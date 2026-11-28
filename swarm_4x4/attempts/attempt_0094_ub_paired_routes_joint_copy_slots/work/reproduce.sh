#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
p=../../.venv/bin/python
export PYTHONDONTWRITEBYTECODE=1
"$p" work/dual_replay.py
"$p" work/fork_sat.py --roots 7 11 30 --window 5 --extra 1 --overlap 7 11 \
    --budgets work/dual/budgets.json --seconds 20 --output work/reproduced_twin.ir
bash work/check.sh work/reproduced_twin.ir

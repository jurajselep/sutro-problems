#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
py=../../.venv/bin/python
"$py" work/replay_prices.py
"$py" work/tier_flow.py --prices work/prices.json --cap 665 --seconds 70 --workers 1 \
    --roots 7 11 15 29 30 31 96 102 105 109 117 121 --window 63 104 \
    --force 31 64 67 1 2 --force 30 75 79 1 2 --force 29 89 93 1 2 \
    --force 11 70 85 1 2 --force 15 73 83 1 2 --birth-tier 121 1 \
    --out work/reproduced.ir
cmp candidate/best_4x4.ir work/reproduced.ir
"$py" work/audit.py work/control.ir candidate/best_4x4.ir work/reproduced.ir
bash work/check.sh work/reproduced.ir work/check_reproduced

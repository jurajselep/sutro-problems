#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
py=../../.venv/bin/python
"$py" work/replay_prices.py
"$py" work/price_face.py --workers 1 --seconds 45
"$py" work/interval_routes.py --roots $(seq 0 31) --release $(seq 32 143) \
    --window 0 112 --mask-plan work/face_alternate.json --prices work/prices.json \
    --workers 1 --seconds 28 --out work/reproduced.ir
cmp candidate/best_4x4.ir work/reproduced.ir
"$py" work/audit.py work/control.ir candidate/best_4x4.ir work/max_suffix_overlap.ir
bash work/check.sh work/reproduced.ir work/check_reproduced

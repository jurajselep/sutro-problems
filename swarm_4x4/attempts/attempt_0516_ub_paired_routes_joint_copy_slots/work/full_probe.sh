#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cap="$1"
shift
exec ../../.venv/bin/python work/interval_routes.py \
    --roots $(seq 0 31) --release $(seq 32 143) --window 0 112 \
    --gaps work/allowed_gaps.json --prices work/prices.json --max-address "$cap" \
    --seconds 70 --workers 2 --hint --out "work/full_$cap.ir" "$@"

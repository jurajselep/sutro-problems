#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
solver=../../.venv/bin/python
for budget in 26 27 28 29; do
    extra=()
    case "$budget" in
        26) extra+=(--overlap 29 90 94) ;;
        27) extra+=(--overlap 29 90 94 --overlap 31 65 68) ;;
        28) extra+=(--overlap 11 71 86 --overlap 30 76 80 --overlap 31 65 68) ;;
        29) extra+=(--overlap 11 71 86 --overlap 15 74 84 --overlap 30 76 80 --overlap 31 65 68) ;;
    esac
    "$solver" work/interval_routes.py --roots 3 7 11 15 28 29 30 31 \
        --release $(seq 95 143) --window 60 109 --gaps work/allowed_gaps.json \
        --prices work/prices.json --overlap 7 68 80 --copy-cap "$budget" \
        --seconds 10 --out "work/frontier_$budget.ir" "${extra[@]}" >"work/frontier_$budget.log" &
done
wait
for budget in 26 27 28 29; do
    head -n 2 "work/frontier_$budget.log"
done

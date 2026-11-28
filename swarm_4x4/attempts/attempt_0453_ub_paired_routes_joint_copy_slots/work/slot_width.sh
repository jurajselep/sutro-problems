#!/usr/bin/env bash
set -eu
run() {
  local width=$1
  PYTHONDONTWRITEBYTECODE=1 ../../.venv/bin/python work/tier_flow.py --prices work/prices.json --seconds 50 --workers 1 --cap 665 --width "$width" --out "work/width_$width.ir" \
    --roots 7 11 15 29 30 31 96 102 105 109 117 121 --window 63 104 \
    --force 31 64 67 1 2 --force 30 75 79 1 2 --force 29 89 93 1 2 \
    --force 11 70 85 1 2 --force 15 73 83 1 2 --birth-tier 121 1 \
    >"work/width_$width.log" 2>&1
}
run 1 &
run 2 &
wait

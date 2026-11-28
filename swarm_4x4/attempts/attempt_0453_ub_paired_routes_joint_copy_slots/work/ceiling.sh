#!/usr/bin/env bash
set -eu
run() {
  local name=$1
  shift
  PYTHONDONTWRITEBYTECODE=1 ../../.venv/bin/python work/tier_flow.py --prices work/prices.json --seconds 55 --workers 1 --out "work/$name.ir" "$@" >"work/$name.log" 2>&1
}
base=(--roots 7 11 15 28 29 30 31 96 102 105 109 117 121 135 136 138 --window 63 107
      --force 31 64 67 1 2 --force 30 75 79 1 2 --force 29 89 93 1 2
      --force 11 70 85 1 2 --force 15 73 83 1 2 --birth-tier 121 1)
run seventh_b30_t2 "${base[@]}" --force 28 103 104 1 2 --cap 665 &
run seventh_b30_t3 "${base[@]}" --force 28 103 106 1 3 --cap 665 &
run sixth_short "${base[@]}" --short-capture 7 79 89 3 --extra 2 --cap 665 &
run b33_at70_cutoff --roots 7 29 30 31 109 121 122 123 --window 63 103 --cap 665 --force 30 75 79 1 2 --force 29 89 93 1 2 --force 31 70 73 1 2 --birth-tier 121 1 &
wait

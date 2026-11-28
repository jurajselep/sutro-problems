#!/usr/bin/env bash
set -eu
run() {
  local name=$1
  shift
  PYTHONDONTWRITEBYTECODE=1 ../../.venv/bin/python work/tier_flow.py --prices work/prices.json --seconds 80 --workers 2 --cap 665 --out "work/$name.ir" "$@" >"work/$name.log" 2>&1
}
run five --roots 7 11 15 29 30 31 102 105 109 115 117 121 --window 63 104   --force 30 75 79 1 2 --force 29 89 93 1 2 --force 11 70 85 1 2 --force 15 73 83 1 2   --birth-tier 121 1 &
run a0_start --roots 3 7 11 15 29 30 31 96 102 105 109 117 121 --window 63 108   --force 3 64 75 1 4 --force 30 75 79 1 2 --force 29 89 93 1 2   --force 11 70 85 1 2 --force 15 73 83 1 2 --birth-tier 121 1 &
run sixth_b33 --roots 7 11 15 29 30 31 96 102 105 109 117 121 --window 63 104   --force 31 64 67 1 2 --force 30 75 79 1 2 --force 29 89 93 1 2   --force 11 70 85 1 2 --force 15 73 83 1 2 --birth-tier 121 1 &
wait

#!/usr/bin/env bash
set -eu
run() {
  local name=$1
  shift
  PYTHONDONTWRITEBYTECODE=1 ../../.venv/bin/python work/tier_flow.py --prices work/prices.json --seconds 35 --workers 1 --cap 665 --out "work/$name.ir" "$@" >"work/$name.log" 2>&1
}
run b2_at83 --roots 7 15 29 30 109 115 116 121 --window 67 104 --force 30 83 85 1 2 --force 29 89 93 1 2 --birth-tier 121 1 &
run b1_at93 --roots 3 7 29 30 121 125 126 127 --window 67 104 --force 30 75 79 1 2 --force 29 93 97 1 2 --birth-tier 125 1 &
run include_a2 --roots 7 11 29 30 31 102 109 117 121 --window 63 104 --force 30 75 79 1 2 --force 29 89 93 1 2 --force 11 70 85 1 2 --birth-tier 121 1 &
run include_a3 --roots 7 15 29 30 31 105 109 115 121 --window 63 104 --force 30 75 79 1 2 --force 29 89 93 1 2 --force 15 73 83 1 2 --birth-tier 121 1 &
wait
run compact --roots 7 11 15 28 29 30 31 109 121 --window 63 107 --release 3 38 42 57 61 81 88 114 119 --force 30 75 79 1 2 --force 29 89 93 1 2 --birth-tier 121 1 &
run early_backups --roots 0 4 8 12 16 17 18 19 32 33 34 35 --window 0 15 --force 16 0 1 1 2 &
run long_a --roots 7 11 15 29 30 31 109 121 122 123 --window 63 104 --force 30 75 79 1 2 --force 29 89 93 1 2 --force 7 67 89 1 3 --read-tier 7 104 2 --birth-tier 121 1 &
run b1_tail --roots 7 11 15 29 30 121 129 133 --window 67 104 --force 30 75 79 1 2 --force 29 89 93 1 2 --read-tier 29 101 1 --birth-tier 121 1 &
wait

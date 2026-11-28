#!/usr/bin/env bash
set -eu
run() {
  local name=$1
  shift
  ../../.venv/bin/python work/tier_flow.py --prices work/prices.json --seconds 55 --workers 2 --out "work/$name.ir" "$@" >"work/$name.log" 2>&1
}
run priced_both_b --roots 7 29 30 109 121 122 123 --window 67 103 --force 30 75 79 1 2 --force 29 89 93 1 2 --birth-tier 121 1 &
run priced_three_b --roots 7 29 30 31 109 121 122 123 --window 63 103 --force 30 75 79 1 2 --force 29 89 93 1 2 --force 31 70 73 1 2 --birth-tier 121 1 &
run priced_tier_four_free --roots 7 30 57 109 --window 64 89 --release 49 53 57 61 81 88 98 104 114 119 --force 30 75 79 1 2 --read-tier 7 79 4 --read-tier 7 89 4 &
run priced_bridge_cutoff --roots 7 29 30 109 121 122 123 --window 67 103 --cap 664 &
wait

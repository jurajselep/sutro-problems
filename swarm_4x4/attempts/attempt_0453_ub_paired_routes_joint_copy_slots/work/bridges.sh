#!/usr/bin/env bash
set -eu
run() {
  local name=$1
  shift
  ../../.venv/bin/python work/tier_flow.py --seconds 45 --workers 2 --out "work/$name.ir" "$@" >"work/$name.log" 2>&1
}
run calibration --roots 7 30 --window 67 80 --force 30 75 79 1 2 &
run late_handoff --roots 7 29 121 122 123 --window 84 99 --force 29 89 93 1 2 --birth-tier 121 1 &
run late_handoff_two_a --roots 7 29 121 122 123 --window 77 104 --force 29 89 93 1 2 --birth-tier 121 1 --read-tier 7 79 3 --read-tier 7 89 3 &
run released_tier_four --roots 7 30 57 109 --window 66 83 --force 30 75 79 1 2 --read-tier 7 79 4 --read-tier 7 89 4 &
wait

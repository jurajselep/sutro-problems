#!/usr/bin/env bash
set -eu
run() {
  local name=$1
  shift
  PYTHONDONTWRITEBYTECODE=1 ../../.venv/bin/python work/tier_flow.py --prices work/prices.json --seconds 65 --workers 2 --out "work/$name.ir" "$@" >"work/$name.log" 2>&1
}
run short_early --roots 7 29 30 121 122 123 --window 74 104 --force 29 89 93 1 2 --birth-tier 121 1 --short-capture 7 79 89 3 &
run short_late --roots 7 28 29 121 122 123 --window 67 105 --force 29 89 93 1 2 --birth-tier 121 1 --short-capture 7 89 104 3 &
run short_tier_four --roots 7 29 30 57 81 121 122 123 --window 67 104 --release 49 53 61 88 98 104 114 119 --force 29 89 93 1 2 --birth-tier 121 1 --short-capture 7 79 89 4 &
run late_three_windows --roots 7 28 29 30 31 109 121 122 123 --window 63 107 --extra 2 --cap 665 --force 30 75 79 1 2 --force 29 89 93 1 2 --force 28 103 106 1 2 --birth-tier 121 1 &
wait

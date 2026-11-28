#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
run() {
    local label=$1
    shift
    ../../.venv/bin/python work/pinned_fork.py --forks 7 30 --coincident-forks \
        --pin-cut 75 --window 66 90 --width 4 --cap 668 --seconds 25 \
        --prices work/prices.json --output "work/local_cost_${label}.ir" "$@" \
        > "work/local_cost_${label}.log"
}
run tier4 --roots 3 7 30 --free-tiers 53 57 61 81 88 98 104 &
run handoff --roots 7 29 30 109 --free-tiers 105 106 107 108 110 --extra 2 \
    --move-read 30 79 --move-read 29 89 &
wait

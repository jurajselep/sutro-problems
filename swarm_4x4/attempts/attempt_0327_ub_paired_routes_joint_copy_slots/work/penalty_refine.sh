#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
run() {
    local name=$1
    shift
    ../../.venv/bin/python work/replica_intervals.py --cap 668 --seconds 25 --workers 2 --output "work/${name}.ir" "$@" > "work/${name}.log" 2>&1
    printf '%s ' "$name"
    tr '\n' ' ' < "work/${name}.log"
    printf '\n'
}
run near_7_30_fixed --roots 7 11 15 29 30 31 --forks 7 30 --coincident-forks --window 63 91 --width 5
run near_7_30_tiers --roots 7 29 30 31 --forks 7 30 --coincident-forks --window 65 91 --width 4 --free-tiers 3 11 15 87 88 90 91 92 93 95 98 101 104 106 110 114 116
run near_7_31_fixed --roots 7 11 15 29 30 31 --forks 7 31 --coincident-forks --window 61 89 --width 5
run near_7_31_tiers --roots 7 29 30 31 --forks 7 31 --coincident-forks --window 62 89 --width 4 --free-tiers 3 11 15 87 88 90 91 92 93 95 98 101 104 106 110 114 116

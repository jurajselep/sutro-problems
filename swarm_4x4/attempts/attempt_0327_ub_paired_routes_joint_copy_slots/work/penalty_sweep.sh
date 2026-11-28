#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
run() {
    local name=$1
    shift
    ../../.venv/bin/python work/replica_intervals.py --cap 680 --seconds 14 --output "work/${name}.ir" "$@" > "work/${name}.log" 2>&1
    printf '%s ' "$name"
    tr '\n' ' ' < "work/${name}.log"
    printf '\n'
}
run penalty_7_31 --roots 7 31 --forks 7 31 --coincident-forks --window 62 74 --width 5
run penalty_7_30 --roots 7 30 --forks 7 30 --coincident-forks --window 70 85 --width 5
run penalty_29_30 --roots 29 30 --forks 29 30 --coincident-forks --window 74 91 --width 5
run penalty_18_19 --roots 18 19 --forks 18 19 --coincident-forks --window 7 13 --width 5
run penalty_5_9 --roots 5 9 --forks 5 9 --coincident-forks --window 17 31 --width 5
run penalty_0_8 --roots 0 8 --forks 0 8 --coincident-forks --window 0 13 --width 5

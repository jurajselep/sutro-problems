#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
run() {
    local name=$1
    shift
    ../../.venv/bin/python work/replica_intervals.py --dual work/dual.json --tight-gaps work/tight_gaps.json --maximum-copies 26 --seconds 22 --workers 2 --output "work/${name}.ir" "$@" > "work/${name}.log" 2>&1
    printf '%s ' "$name"
    tr '\n' ' ' < "work/${name}.log"
    printf '\n'
}
run few_4 --roots 7 29 30 31 --forks 29 30 --width 5 --recolor --minimize-copies
run few_7 --roots 3 7 11 15 29 30 31 --forks 29 30 --width 5 --recolor --minimize-copies
run few_12 --roots 2 3 6 7 10 11 14 15 28 29 30 31 --forks 29 30 --width 5 --recolor --minimize-copies
run few_with_incumbent_fork --roots 2 3 6 7 10 11 14 15 28 29 30 31 --forks 7 29 30 --width 5 --recolor --minimize-copies

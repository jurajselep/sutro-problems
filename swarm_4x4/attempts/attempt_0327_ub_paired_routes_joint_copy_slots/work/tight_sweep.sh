#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
run() {
    local name=$1
    shift
    ../../.venv/bin/python work/replica_intervals.py --dual work/dual.json --tight-gaps work/tight_gaps.json --seconds 35 --workers 2 --output "work/${name}.ir" "$@" > "work/${name}.log" 2>&1
    printf '%s ' "$name"
    tr '\n' ' ' < "work/${name}.log"
    printf '\n'
}
run tight_global --roots 7 11 15 29 30 31 --forks 7 29 30 31 --width 5 --recolor --minimize-copies
run tight_partial --roots 7 29 30 31 92 93 96 134 137 --forks 29 30 --window 55 108 --width 5 --recolor --require-partial-copy --minimize-copies
run tight_all_partial --roots 7 29 30 31 43 55 60 63 87 88 92 93 96 134 137 --width 5 --recolor --require-partial-copy --minimize-copies
run tight_min --roots 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 --forks 29 30 --width 5 --recolor --minimize-copies
run tight_min_fixed --roots 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 --forks 29 30 --width 5 --minimize-copies

#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
run() {
    local name=$1
    shift
    ../../.venv/bin/python work/replica_intervals.py --dual work/dual.json --seconds 16 --workers 2 --output "work/${name}.ir" "$@" > "work/${name}.log" 2>&1
    printf '%s ' "$name"
    tr '\n' ' ' < "work/${name}.log"
    printf '\n'
}
run dual_global --roots 7 11 15 29 30 31 --forks 7 29 30 31 --width 5 --recolor --minimize-copies
run dual_partial --roots 7 29 30 31 87 88 92 93 --forks 29 30 --window 55 105 --width 5 --recolor --require-partial-copy --minimize-copies
run dual_same_7_31 --roots 7 11 15 29 30 31 --forks 7 31 --coincident-forks --window 59 105 --width 5 --recolor --minimize-copies
run dual_same_7_30 --roots 7 11 15 29 30 31 --forks 7 30 --coincident-forks --window 59 105 --width 5 --recolor --minimize-copies
run dual_same_7_29 --roots 7 11 15 29 30 31 --forks 7 29 --coincident-forks --window 59 105 --width 5 --recolor --minimize-copies
run dual_same_11_15 --roots 7 11 15 29 30 31 --forks 11 15 --coincident-forks --window 59 105 --width 5 --recolor --minimize-copies
run dual_same_11_30 --roots 7 11 15 29 30 31 --forks 11 30 --coincident-forks --window 59 105 --width 5 --recolor --minimize-copies
run dual_same_15_30 --roots 7 11 15 29 30 31 --forks 15 30 --coincident-forks --window 59 105 --width 5 --recolor --minimize-copies
run dual_same_29_30 --roots 7 11 15 29 30 31 --forks 29 30 --coincident-forks --window 59 105 --width 5 --recolor --minimize-copies
run dual_early_17_18 --roots 16 17 18 19 20 21 22 23 --forks 17 18 --coincident-forks --width 5 --recolor --minimize-copies
run dual_mid_25_26 --roots 5 6 7 9 10 11 24 25 26 27 --forks 25 26 --coincident-forks --window 35 70 --width 5 --recolor --minimize-copies

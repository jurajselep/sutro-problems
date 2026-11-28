#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
run() {
    local name=$1
    shift
    ../../.venv/bin/python work/replica_intervals.py --dual work/dual.json --tight-gaps work/tight_gaps.json --seconds 12 --workers 2 --output "work/${name}.ir" "$@" > "work/${name}.log" 2>&1
    printf '%s ' "$name"
    tr '\n' ' ' < "work/${name}.log"
    printf '\n'
}
run early_same_0_16 --roots 0 1 4 8 12 16 17 18 19 23 --forks 0 16 --coincident-forks --window 0 20 --width 5 --recolor
run early_same_0_8 --roots 0 1 4 8 12 16 17 18 19 23 --forks 0 8 --coincident-forks --window 0 20 --width 5 --recolor
run early_same_1_23 --roots 0 1 4 8 12 16 17 18 19 23 --forks 1 23 --coincident-forks --window 0 20 --width 5 --recolor
run early_same_18_19 --roots 0 1 4 8 12 16 17 18 19 23 --forks 18 19 --coincident-forks --window 0 20 --width 5 --recolor
run mid_same_5_9 --roots 1 2 5 6 9 13 20 21 22 23 24 --forks 5 9 --coincident-forks --window 16 45 --width 5 --recolor
run mid_same_21_22 --roots 1 2 5 6 9 13 20 21 22 23 24 --forks 21 22 --coincident-forks --window 16 45 --width 5 --recolor
run mid_same_24_6 --roots 1 2 5 6 9 13 20 21 22 23 24 --forks 24 6 --coincident-forks --window 16 46 --width 5 --recolor
run late_same_14_27 --roots 2 3 6 10 14 24 25 26 27 31 --forks 14 27 --coincident-forks --window 38 66 --width 5 --recolor
run late_same_27_31 --roots 2 3 6 10 14 24 25 26 27 31 --forks 27 31 --coincident-forks --window 38 66 --width 5 --recolor
run late_same_3_31 --roots 2 3 6 10 14 24 25 26 27 31 --forks 3 31 --coincident-forks --window 38 74 --width 5 --recolor
run late_same_3_29 --roots 3 7 11 15 29 30 31 --forks 3 29 --coincident-forks --window 55 107 --width 5 --recolor

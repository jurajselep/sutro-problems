#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
p=../../.venv/bin/python
run() {
    local label=$1
    shift
    "$p" work/fork_sat.py --output "work/$label.ir" --budgets work/dual/budgets.json "$@" > "work/$label.log"
    cat "work/$label.log"
}
run twin_25 --roots 7 11 29 30 31 --extra 1 --overlap 7 11 --max-copies 25 --seconds 35
run broad_24 --roots 5 6 7 9 10 11 13 14 15 23 28 29 30 31 --extra 1 --max-copies 24 --seconds 60
run late_five_28 --roots 7 11 29 30 31 --window 6 --extra 1 --overlap 7 11 29 30 31 --max-copies 28 --seconds 35
run suffix_26 --roots 7 11 15 28 29 30 31 --window 6 --extra 1 --overlap 7 11 29 --max-copies 26 --seconds 45

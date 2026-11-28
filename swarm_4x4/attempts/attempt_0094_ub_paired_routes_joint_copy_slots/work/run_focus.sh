#!/usr/bin/env bash
set -euo pipefail
p=../../.venv/bin/python
export PYTHONDONTWRITEBYTECODE=1
run() {
    local label=$1
    shift
    "$p" work/fork_sat.py --output "work/$label.ir" --budgets work/dual/budgets.json "$@" > "work/$label.log"
    cat "work/$label.log"
}
run priced_control --roots 7 11 30 --window 4 --extra 1 --seconds 12
run priced_twin --roots 7 11 30 --window 5 --extra 1 --overlap 7 11 --seconds 45
run priced_change --roots 7 11 30 31 29 --window 6 --extra 1 --require-change --seconds 45
run fewer_copies --roots 6 7 10 11 15 28 29 30 31 --window 6 --extra 1 --max-copies 24 --seconds 60

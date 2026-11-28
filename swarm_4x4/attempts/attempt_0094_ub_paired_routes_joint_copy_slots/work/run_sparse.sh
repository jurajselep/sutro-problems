#!/usr/bin/env bash
set -euo pipefail
p=../../.venv/bin/python
export PYTHONDONTWRITEBYTECODE=1
run() {
    local label=$1
    shift
    "$p" work/fork_sat.py --output "work/$label.ir" --budgets work/dual/budgets.json \
        --copy-floors --slots-per-run 2 "$@" > "work/$label.log"
    cat "work/$label.log"
}
run sparse_24 --roots 5 6 7 9 10 11 13 14 15 23 28 29 30 31 --extra 1 --max-copies 24 --seconds 50
run sparse_two_25 --roots 5 6 7 9 10 11 13 14 15 23 28 29 30 31 --extra 1 --min-overlaps 2 --max-copies 25 --seconds 65
run sparse_late_five --roots 7 11 29 30 31 --window 6 --extra 1 --overlap 7 11 29 30 31 --max-copies 29 --seconds 30

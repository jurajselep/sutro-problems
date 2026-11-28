#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1
for root in 43 55 60 63 87 88 92 93 96 134 137; do
    ../../.venv/bin/python work/replica_intervals.py --roots "$root" --require-partial-copy \
        --width 5 --cap 675 --seconds 4 --output "work/partial_${root}.ir" > "work/partial_${root}.log" 2>&1
    printf '%s ' "$root"
    tr '\n' ' ' < "work/partial_${root}.log"
    printf '\n'
done

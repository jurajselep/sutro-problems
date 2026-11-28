#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --output "work/${tag}.ir" --recolor-exit --compress-exit "$@" >"work/${tag}.log" 2>&1; }
run low-churn --band 12 --promotions 2 --direct-live --seconds 45 &
run churn-4 --band 8 --promotions 4 --interval --seconds 48 &
run exit-one --band 10 --promotions 1 --no-exit-spill --direct-live --seconds 40 &
run neutral-shift --band 8 --promotions 3 --changed 3 --interval --cap 665 --seconds 45 &
wait

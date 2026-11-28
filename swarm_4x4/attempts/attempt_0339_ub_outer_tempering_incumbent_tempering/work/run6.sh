#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --output "work/${tag}.ir" --recolor-exit --compress-exit "$@" >"work/${tag}.log" 2>&1; }
run swap-12 --stage-order 3 1 2 0 --stage-complete --active 96 --band 18 --interval --seconds 30 &
run swap-01 --stage-order 3 2 0 1 --stage-complete --active 109 --band 18 --interval --seconds 30 &
run swap-12-overlap --stage-order 3 1 2 0 --active 96 --band 17 --interval --seconds 45 &
run swap-01-overlap --stage-order 3 2 0 1 --active 109 --band 17 --interval --tree --seconds 45 &
wait

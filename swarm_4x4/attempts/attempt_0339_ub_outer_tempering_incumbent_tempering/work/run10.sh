#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --workers 1 --output "work/${tag}.ir" --recolor-exit --compress-exit "$@" >"work/${tag}.log" 2>&1; }
run trees-index --tree --band 7 --seconds 45 --direct-live &
run trees-interval --tree --band 10 --seconds 55 --interval &
wait
run trees-interleave --tree --stage-order 3 2 1 0 --band 18 --seconds 52 --interval &
run trees-capture --tree --tree-roots 84 89 93 97 101 --band 10 --moves $(seq 80 103) --seconds 45 --direct-live &
wait

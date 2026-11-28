#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --workers 1 --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1; }
run tie-joint-109 --input work/neutral-109.ir --moves $(seq 96 122) --recolor-exit --compress-exit --tree --tree-roots 101 105 112 116 120 --interval --seconds 24 &
run tie-joint-128 --input work/neutral-128.ir --moves 89 105 112 $(seq 120 136) --band 47 --recolor-exit --compress-exit --tree --tree-roots 124 126 130 135 --direct-live --seconds 24 &
wait

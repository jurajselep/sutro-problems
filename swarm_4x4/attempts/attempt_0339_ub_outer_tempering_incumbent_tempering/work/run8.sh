#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --output "work/${tag}.ir" --recolor-exit --compress-exit "$@" >"work/${tag}.log" 2>&1; }
run early-A13 --remove 86 --moves $(seq 80 99) --retier 85 1 2 --tree --tree-roots 89 93 --band 12 --interval --seconds 50 &
run early-A13-direct --remove 85 --moves $(seq 80 96) --retier 86 2 2 --tree --tree-roots 89 93 --band 10 --direct-live --seconds 50 &
run A13-A33 --remove 86 --moves $(seq 82 113) --retier 85 2 2 --retier 94 2 3 --band 12 --interval --seconds 55 &
run late-relay --relay 14 125 --active 110 --retier 137 1 2 --band 7 --interval --seconds 55 &
wait

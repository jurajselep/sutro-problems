#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --workers 1 --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1; }
run tight-early --cut 86 --cut-owner 85 --moves $(seq 80 101) --tree --tree-roots 84 89 93 97 101 --direct-live --linear 2 --band 12 --seconds 35 &
run alternate-early --cut 86 --cut-owner 83 --moves $(seq 80 101) --tree --tree-roots 84 89 93 97 101 --interval --band 12 --seconds 35 &
wait
run mid-cut --cut 86 --moves $(seq 80 98) --route --route-roots 7 11 15 --tree --tree-roots 84 89 93 --direct-live --linear 2 --band 11 --seconds 35 &
run stage-reverse --stage-order 3 0 2 1 --reduction-packets 101 --packet-slack 4 --tree --stage-complete --active 94 --band 38 --recolor-exit --compress-exit --interval --seconds 35 &
wait

#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1; }
run gap1 --moves $(seq 80 98) --direct-live --route --seconds 20 &
run gap2 --moves $(seq 96 113) --direct-live --route --seconds 20 &
run gap3 --moves $(seq 105 121) --direct-live --route --seconds 20 &
run gap4 --moves $(seq 116 136) --direct-live --route --seconds 20 &
wait
run drop85 --moves $(seq 80 98) --direct-live --remove 85 --seconds 20 &
run drop86 --moves $(seq 80 98) --direct-live --remove 86 --seconds 20 &
run spot-exit --moves $(seq 118 136) --direct-live --recolor-exit --no-exit-spill --seconds 30 &
run mul-order --band 6 --order mul --direct-live --seconds 40 &
wait

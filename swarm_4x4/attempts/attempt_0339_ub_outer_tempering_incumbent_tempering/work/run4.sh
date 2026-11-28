#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1; }
run fixed-exit --active 137 --band 0 --recolor-exit --cap 665 --seconds 12 &
run terminal --moves 89 $(seq 126 136) --band 57 --recolor-exit --no-exit-spill --direct-live --seconds 22 &
run hinge --moves 89 93 97 105 112 120 124 126 $(seq 127 136) --band 57 --recolor-exit --no-exit-spill --direct-live --seconds 35 &
run final-order --moves $(seq 124 136) --band 12 --recolor-exit --no-exit-spill --direct-live --seconds 22 &
wait

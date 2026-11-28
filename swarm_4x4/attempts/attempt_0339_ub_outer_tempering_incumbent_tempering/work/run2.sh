#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1; }
run exit-narrow --active 111 --band 6 --tree --route --recolor-exit --seconds 35 &
run drop --active 103 --band 7 --tree --route --drop 1 --seconds 35 &
run handoff --active 103 --band 8 --route --relay 14 110 --seconds 35 &
run cut --active 102 --band 8 --route --cut 109 --list-cut --seconds 25 &
wait

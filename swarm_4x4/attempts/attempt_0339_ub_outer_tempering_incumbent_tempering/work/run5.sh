#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --output "work/${tag}.ir" --recolor-exit --compress-exit "$@" >"work/${tag}.log" 2>&1; }
run packed-flat --active 137 --interval --seconds 12 --cap 665 &
run packed-end --moves 89 $(seq 119 136) --band 57 --interval --seconds 30 --no-exit-spill &
run packed-banded --band 7 --interval --seconds 55 &
run packed-mid --moves $(seq 90 110) --band 10 --interval --seconds 32 --preserve-exit-tier &
wait

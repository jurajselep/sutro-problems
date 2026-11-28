#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --workers 1 --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1; }
run final-B30-early --before 127 125 --before 128 125 --moves $(seq 117 136) --tree --tree-roots 124 126 130 135 --recolor-exit --compress-exit --direct-live --band 16 --seconds 16 &
run final-B30-late --before 126 127 --precede 130 121 --moves $(seq 117 136) --tree --tree-roots 124 126 130 135 --recolor-exit --compress-exit --interval --band 16 --seconds 16 &
wait

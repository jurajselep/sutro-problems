#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --workers 1 --output "work/${tag}.ir" --recolor-exit --compress-exit "$@" >"work/${tag}.log" 2>&1; }
run exit-c30 --no-exit-spill --retier 89 4 4 --retier 135 2 2 --retier 136 1 1 --moves 89 93 97 105 112 116 120 124 $(seq 125 136) --band 52 --interval --seconds 28 &
run exit-c20 --no-exit-spill --retier 89 4 4 --retier 134 1 1 --retier 135 2 2 --retier 136 2 2 --moves 89 93 97 105 112 116 120 124 $(seq 125 136) --band 52 --direct-live --seconds 28 &
wait
run exit-c10 --retier 130 1 1 --retier 135 3 3 --retier 89 4 5 --moves $(seq 119 136) --band 18 --tree --tree-roots 124 126 130 135 --interval --seconds 26 &
run exit-different --exit-savings-only --retier 89 3 4 --retier 130 2 3 --band 10 --tree --tree-roots 89 93 101 105 112 116 120 124 --direct-live --seconds 26 &
wait

#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1; }
run exit-lns --recolor-exit --compress-exit --tree --route --interval --cap 665 --band 16 --seconds 90 --complete-hint --lns --workers 3 &
run pinned-lns --tree --tree-roots 89 93 101 105 112 116 120 124 135 --route --cap 665 --band 15 --seconds 85 --complete-hint --lns --workers 3 &
run cut-list --cut 86 --moves $(seq 82 91) --list-cut --band 9 --seconds 3 --cap 665 &
wait

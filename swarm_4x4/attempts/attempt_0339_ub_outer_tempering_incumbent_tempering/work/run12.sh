#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --workers 1 --output "work/${tag}.ir" --recolor-exit --compress-exit "$@" >"work/${tag}.log" 2>&1; }
run A03-first --relay 14 83 --relay-users 82 98 117 --retier 137 1 2 --precede 117 85 90 94 --band 52 --interval --seconds 64 &
run A03-first2 --relay 14 83 --relay-users 82 98 --retier 137 1 2 --precede 98 85 90 94 --band 25 --direct-live --seconds 58 &
wait
run A03-back --relay 14 108 --relay-users 98 117 132 --retier 137 1 2 --before 95 98 --before 98 85 --band 45 --interval --seconds 50 &
run A03-final3 --relay 14 100 --relay-users 98 117 132 --retier 137 1 2 --band 12 --interval --active 94 --seconds 48 &
wait

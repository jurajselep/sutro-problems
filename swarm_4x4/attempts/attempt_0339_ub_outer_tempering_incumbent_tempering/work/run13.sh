#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --workers 1 --output "work/${tag}.ir" --recolor-exit --compress-exit "$@" >"work/${tag}.log" 2>&1; }
run zero-promotions --band 57 --promotions 0 --interval --seconds 35 &
run chain-near --stage-order 3 2 1 0 --reduction-packets 101 --packet-slack 2 --tree --band 15 --interval --seconds 48 &
wait
run chain-wide --reduction-packets 89 --packet-slack 3 --tree --band 23 --interval --seconds 52 &
run band-maxlp --band 7 --linear 2 --direct-live --seconds 49 &
wait

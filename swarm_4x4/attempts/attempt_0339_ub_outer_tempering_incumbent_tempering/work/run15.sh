#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --workers 1 --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1; }
for a in 80 96 109 128 134; do
    b=$((a+1))
    run "neutral-${a}" --swapped "$a" "$b" --moves "$a" "$b" --cap 665 --seconds 3
done
for a in 80 96 109 128 134; do
    if test -f "work/neutral-${a}.ir"; then
        run "replay-${a}" --input "work/neutral-${a}.ir" --moves $(seq "$((a>85?a-5:80))" "$((a<130?a+6:136))") --tree --recolor-exit --compress-exit --direct-live --seconds 7
    fi
done

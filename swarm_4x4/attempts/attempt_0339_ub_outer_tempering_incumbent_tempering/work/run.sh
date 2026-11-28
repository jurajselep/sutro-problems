#!/usr/bin/env bash
export PYTHONPATH=../../..
run() {
  tag="$1"; shift
  ../../.venv/bin/python -B work/frontier.py --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1
}
run narrow --active 111 --band 6 --tree --route --seconds 24 &
run middle --active 96 --band 6 --tree --route --seconds 35 &
run cmp --active 96 --band 6 --tree --route --interval --seconds 35 &
run fixed --band 8 --seconds 35 &
wait

#!/usr/bin/env bash
export PYTHONPATH=../../..
run() { tag="$1"; shift; ../../.venv/bin/python -B work/frontier.py --workers 1 --output "work/${tag}.ir" "$@" >"work/${tag}.log" 2>&1; }
for v in 80 81 82 83 85 86 87 88 90 91 -100; do
  run "owner-${v}" --cut 86 --cut-owner "$v" --moves $(seq 82 91) --list-cut --tree --tree-roots 84 89 --direct-live --band 9 --seconds 5
done

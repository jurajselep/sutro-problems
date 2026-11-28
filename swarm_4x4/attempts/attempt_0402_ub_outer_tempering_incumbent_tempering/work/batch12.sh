#!/usr/bin/env bash
set -eu
export PYTHONPATH=../../.. PYTHONDONTWRITEBYTECODE=1
for column in c22-first c12-last; do
  if [ "$column" = c22-first ]; then
    order=(--before 112 102)
  else
    order=(--before 112 105 --before 106 102)
  fi
  ../../.venv/bin/python work/window.py --output "work/${column}.ir" --left 69 --right 137 --exit-color --pool --band 16 --moves $(seq 94 116) --packet 98 101 --packet 102 105 --packet 110 112 --tree 100 104 111 --max-retiers 8 "${order[@]}" --seconds 13 >"work/logs/${column}.log" 2>&1 &
done
wait

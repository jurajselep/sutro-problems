#!/usr/bin/env bash
set -eu
export PYTHONPATH=../../.. PYTHONDONTWRITEBYTECODE=1
run() {
  local name="$1"
  shift
  ../../.venv/bin/python work/window.py --output "work/${name}.ir" --left 69 --right 137 --exit-color --pool "$@" >"work/logs/${name}.log" 2>&1
  sed -n '/^window=/p;/^canonical=/p;/^status:/p;/^best_bound:/p;/^walltime:/p' "work/logs/${name}.log"
}
(
run charge-control --band 0 --early-charge 97 0 0 --cap 665 --seconds 6
run charge-left --band 4 --early-charge 97 -8 -1 --route -25 -21 -17 --optional 86 --tree 84 89 93 --frontier 97 2 --max-retiers 7 --seconds 35
run charge-balanced --band 4 --early-charge 97 0 0 --route -25 -21 -17 --optional 86 --tree 84 89 93 100 104 111 --frontier 97 2 --max-retiers 7 --seconds 35
) &
(
run charge-right --band 5 --early-charge 97 1 3 --route -29 -25 --add-copy -29 93 --optional 86 --tree 84 89 93 100 104 111 115 119 123 --frontier 97 4 --max-retiers 10 --seconds 43
run charge-a13 --band 7 --early-charge 109 -8 -1 --route -25 --optional 86 --tree 84 89 93 100 104 111 --frontier 87 2 --max-retiers 6 --seconds 30
) &
wait

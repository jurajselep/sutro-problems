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
run frontier-control --band 0 --cap 665 --frontier 87 0 --frontier 97 0 --seconds 8
run frontier-locked --band 6 --frontier 87 0 --frontier 97 0 --route -25 --optional 86 --tree 84 89 93 100 104 111 --max-retiers 8 --seconds 48
run frontier-trade --band 6 --frontier 87 2 --frontier 97 2 --route -25 --optional 86 --tree 84 89 93 100 104 111 --max-retiers 5 --seconds 48
) &
(
run twin-outputs --band 4 --moves 95 96 97 98 99 100 101 102 103 104 105 106 107 108 109 110 111 112 113 --full-tree 105 112 --frontier 97 1 --max-retiers 5 --seconds 48
run a03-exchange --band 5 --route -29 -25 -21 -17 --add-copy -29 84 --require-add --set-tier 137 2 --set-tier 89 4 --no-exit-spill --max-retiers 7 --frontier 97 4 --seconds 48
) &
wait

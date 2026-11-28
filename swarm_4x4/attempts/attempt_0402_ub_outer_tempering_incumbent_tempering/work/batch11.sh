#!/usr/bin/env bash
set -eu
export PYTHONPATH=../../.. PYTHONDONTWRITEBYTECODE=1
../../.venv/bin/python work/tie_seed.py
run() {
  local name="$1"
  shift
  ../../.venv/bin/python work/window.py --input work/composite-tie.ir --output "work/${name}.ir" --left 69 --right 137 --exit-color --pool "$@" >"work/logs/${name}.log" 2>&1
  sed -n '/^window=/p;/^canonical=/p;/^status:/p;/^best_bound:/p;/^walltime:/p' "work/logs/${name}.log"
}
run tie-control --band 0 --cap 665 --seconds 4
run tie-frontier --band 5 --route -25 --optional 86 --tree 84 89 93 100 104 111 --frontier 87 2 --frontier 97 2 --max-retiers 7 --seconds 34 &
run tie-exit --band 5 --route -29 -25 --add-copy -29 85 --optional 86 --tree 84 89 93 100 104 111 --no-exit-spill --max-retiers 8 --seconds 34 &
wait

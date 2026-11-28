#!/usr/bin/env bash
set -eu
export PYTHONPATH=../../.. PYTHONDONTWRITEBYTECODE=1
run() {
  local name="$1"
  shift
  ../../.venv/bin/python work/window.py --output "work/${name}.ir" "$@" >"work/logs/${name}.log" 2>&1
  sed -n '/^window=/p;/^canonical=/p;/^status:/p;/^best_bound:/p;/^walltime:/p' "work/logs/${name}.log"
}
(
run pooled-control --left 69 --right 137 --band 0 --exit-color --pool --cap 665 --seconds 6
run pooled-fixed --left 69 --right 137 --band 0 --exit-color --pool --route -25 -21 -17 -1 -2 -3 --optional 86 --tree 84 89 93 100 104 111 115 119 123 --seconds 15
run pooled-seam --left 69 --right 137 --band 4 --exit-color --pool --route -25 -21 -17 --optional 86 --tree 84 89 93 100 104 111 115 119 123 --seconds 55
) &
(
run pooled-omit --left 69 --right 137 --band 4 --exit-color --pool --route -25 --drop 86 --tree 89 104 115 --seconds 35
run pooled-noroute --left 69 --right 137 --band 4 --exit-color --pool --tree 84 89 93 100 104 111 115 119 123 --seconds 50
) &
wait

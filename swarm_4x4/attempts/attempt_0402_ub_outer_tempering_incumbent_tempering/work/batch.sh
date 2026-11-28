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
run quick --left 74 --right 97 --band 4 --route -25 -21 -17 -1 --tree 84 89 93 --seconds 12
run capture --left 69 --right 137 --band 5 --route -25 -21 -17 -1 -2 -3 --optional 86 --tree 84 89 93 100 104 111 115 --seconds 52
run cut --left 70 --right 137 --band 4 --route -25 --drop 86 --tree 89 104 115 --seconds 45
) &
(
run fixed --left 74 --right 137 --band 0 --route -25 -21 -17 -1 -2 -3 --optional 86 --tree 84 89 93 100 104 111 115 119 123 --seconds 12
run retime --left 69 --right 137 --band 3 --route -25 -21 -17 -1 -2 -3 --optional 86 --tree 84 89 93 100 104 111 115 119 123 --seconds 52
run indexed --left 77 --right 113 --band 4 --route -25 -21 -17 --tree 84 89 93 100 104 111 --index --seconds 42
) &
wait

#!/usr/bin/env bash
set -eu
export PYTHONPATH=../../.. PYTHONDONTWRITEBYTECODE=1
run() {
  local name="$1"
  shift
  ../../.venv/bin/python work/window.py --output "work/${name}.ir" --left 69 --right 137 --exit-color --pool --route -25 --optional 86 --set-tier 85 1 "$@" >"work/logs/${name}.log" 2>&1
  sed -n '/^window=/p;/^canonical=/p;/^status:/p;/^best_bound:/p;/^walltime:/p' "work/logs/${name}.log"
}
(
run double-a13-local --band 12 --moves $(seq 80 108) --before 95 85 --before 87 96 --must-read 87 85 --must-read 102 85 --tree 84 89 93 100 104 --seconds 49
run double-a13-b32-first --band 12 --moves $(seq 77 108) --before 102 87 --must-read 87 85 --must-read 102 85 --tree 84 89 93 100 104 --seconds 40
) &
(
run double-a13-wide --band 15 --moves $(seq 75 116) --before 95 87 --must-read 87 85 --must-read 102 85 --tree 84 89 93 --full-tree 101 105 112 116 --seconds 51
run double-a13-b31 --band 21 --moves $(seq 80 119) --must-read 102 85 --must-read 113 85 --tree 84 89 93 --full-tree 105 116 --seconds 40
) &
wait

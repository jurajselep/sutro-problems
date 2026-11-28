#!/usr/bin/env bash
set -eu
export PYTHONPATH=../../.. PYTHONDONTWRITEBYTECODE=1
run() {
  local name="$1"
  shift
  ../../.venv/bin/python work/window.py --output "work/${name}.ir" --left 69 --right 137 --exit-color --pool --no-exit-spill "$@" >"work/logs/${name}.log" 2>&1
  sed -n '/^window=/p;/^canonical=/p;/^status:/p;/^best_bound:/p;/^walltime:/p' "work/logs/${name}.log"
}
(
run c33-frees-a03 --band 14 --moves $(seq 75 101) --add-copy -29 83 --route -29 -25 --optional 86 --require-add --set-tier 137 3 --set-tier 89 4 --must-read 82 137 --must-read 98 137 --must-read 117 137 --must-read 132 137 --before 97 137 --tree 84 89 93 --seconds 52
run c33-frees-a03-wider --band 18 --add-copy -29 83 --route -29 -25 -21 -17 --optional 86 --require-add --set-tier 137 3 --set-tier 89 4 --must-read 82 137 --must-read 98 137 --must-read 117 137 --must-read 132 137 --before 97 137 --tree 84 89 93 100 104 111 115 119 123 --seconds 42
) &
(
run late-b33-a13 --band 52 --moves 85 86 87 88 89 $(seq 125 136) --route -25 --optional 86 --before 132 87 --tree 89 --max-retiers 10 --seconds 46
run rejoin-c13 --band 50 --moves $(seq 80 95) $(seq 120 136) --route -25 --optional 86 --before 132 89 --tree 84 89 93 --max-retiers 13 --seconds 48
) &
wait

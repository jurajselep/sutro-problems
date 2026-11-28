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
run early-c13-merge --band 5 --moves $(seq 74 114) --before 88 87 --tree 84 89 93 100 104 111 --max-retiers 6 --seconds 36
run early-c13-c23 --band 6 --moves $(seq 74 114) --before 88 87 --before 92 91 --tree 84 89 93 100 104 111 --max-retiers 8 --seconds 33
) &
(
run c33-frees-a03-exact --band 18 --moves $(seq 75 101) 137 --add-copy -29 85 --route -29 -25 --optional 86 --require-add --set-tier 137 3 --set-tier 89 4 --must-read 82 137 --must-read 98 137 --must-read 117 137 --must-read 132 137 --before 97 137 --tree 84 89 93 --no-exit-spill --max-retiers 8 --seconds 40
run indexed-frontier --band 3 --moves $(seq 80 112) --tree 84 89 93 100 104 111 --frontier 87 2 --frontier 97 2 --max-retiers 5 --index --seconds 33
) &
wait

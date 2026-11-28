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
run full-tree-control --cap 665 --seconds 7 --band 0 --full-tree 101 105 112 116 120 124
run full-tree --seconds 55 --band 3 --full-tree 101 105 112 116 120 124 --tree 84 89 93 --optional 86 --route -25
run early-cheap13 --seconds 35 --band 8 --tree 84 89 93 100 104 111 115 --optional 86 --route -25 -21 -17 --set-tier 85 2
) &
(
run one-copy-cheap13 --seconds 48 --band 9 --tree 84 89 93 100 104 111 115 --route -25 -21 -17 --drop 86 --set-tier 85 2
run full-tree-reroute --seconds 49 --band 4 --full-tree 101 105 112 116 120 124 --tree 84 89 93 --set-tier 86 2 --optional 86 --route -25 -21 -17
) &
wait

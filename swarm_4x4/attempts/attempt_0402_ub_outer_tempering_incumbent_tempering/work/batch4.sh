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
run new-copy-control --band 0 --route -29 --add-copy -29 82 --cap 665 --seconds 8
run a03-tier2 --band 4 --route -29 -25 --add-copy -29 82 --require-add --set-tier 137 2 --optional 86 --tree 84 89 93 100 104 111 --seconds 50
run a03-tier3 --band 4 --route -29 -25 --add-copy -29 82 --require-add --set-tier 137 3 --optional 86 --tree 84 89 93 100 104 111 --seconds 50
) &
(
run staged-a03 --band 5 --route -29 -25 -21 -17 --add-copy -29 98 --require-add --set-tier 137 2 --optional 86 --tree 100 104 111 115 119 123 --seconds 47
run relay-a13 --band 4 --route -25 --add-copy 85 106 --require-add --set-tier 137 2 --optional 86 --tree 89 104 115 --seconds 48
) &
wait

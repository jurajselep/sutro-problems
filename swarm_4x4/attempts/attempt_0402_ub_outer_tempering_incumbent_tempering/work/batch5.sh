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
run early-a03-late-a33 --band 8 --route -29 -17 -25 --add-copy -29 81 --require-add --set-tier 137 2 --set-tier 94 3 --set-tier 89 4 --optional 86 --tree 84 89 93 100 104 111 --seconds 55
run late-spill --band 6 --route -29 -25 --add-copy -29 89 --set-tier 137 3 --optional 86 --full-tree 101 105 112 --tree 84 89 93 --seconds 45
) &
(
run spillfree --band 6 --route -25 -21 -17 --optional 86 --tree 84 89 93 100 104 111 115 119 123 --seconds 53
run postpone-c13 --band 51 --moves 87 88 89 102 103 105 125 126 127 128 129 130 131 132 133 134 135 136 --route -25 -29 --add-copy -29 82 --optional 86 --tree 89 --seconds 48
) &
wait

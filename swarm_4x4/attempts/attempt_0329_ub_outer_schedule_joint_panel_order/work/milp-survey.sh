#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
run() {
  label=$1
  shift
  "$python" work/flow.py --output "work/$label.ir" "$@" > "work/$label.log" 2>&1
}
run fixed-all-lp --panel 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 --relax --target 664 --seconds 10
run fixed-all-mip --panel 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 --highs --target 664 --seconds 40
run mixed-lp --panel 0,4,8,12,13 --band 2 --slots 1 --relax --target 664 --seconds 10
run mixed-mip --panel 0,4,8,12,13 --band 2 --slots 1 --highs --target 664 --seconds 45
run late-mip --panel 1,2,5,6,9,10 --band 2 --slots 2 --highs --target 664 --seconds 45

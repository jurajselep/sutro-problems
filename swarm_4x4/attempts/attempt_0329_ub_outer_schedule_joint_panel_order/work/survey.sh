#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
run() {
  label=$1
  shift
  "$python" work/flow.py --output "work/$label.ir" "$@" > "work/$label.log" 2>&1
}
run balance0 --balance 0 --pinned --seconds 12
run balance2 --panel 1,2,5,6,9,10 --balance 2 --pinned --seconds 12
run bridge-665 --anchor work/bridge-anchor.ir --balance 0 --pressure --band 1 --slots 1 --seconds 20
run bridge-664 --anchor work/bridge-anchor.ir --balance 0 --band 1 --slots 1 --target 664 --seconds 35
run cross-664 --panel 0,1,2,4,5,6,8,9,10,12,13 --band 0 --target 664 --seconds 35
run full-slots --panel 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 --band 0 --target 664 --seconds 45

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python_bin=../../.venv/bin/python
if [[ ${1:-} == --seed ]]; then
    "$python_bin" work/panels.py --outer
    exit
fi
ir=${1:-candidate/best_4x4.ir}
"$python_bin" ../../.locked_eval/evaluator.py --mode ub --ir "$ir"
"$python_bin" work/audit.py "$ir"
checker=(../attempt_0075*/work/check_witness.sh)
bash "${checker[0]}" "$ir"

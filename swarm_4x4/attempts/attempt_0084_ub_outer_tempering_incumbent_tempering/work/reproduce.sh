#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python_bin=../../.venv/bin/python
if [[ ${1:-} == --first-probe ]]; then
    "$python_bin" work/search.py
fi
"$python_bin" work/audit.py 1 candidate/best_4x4.ir
checker=(../attempt_0075*/work/check_witness.sh)
bash "${checker[0]}" candidate/best_4x4.ir

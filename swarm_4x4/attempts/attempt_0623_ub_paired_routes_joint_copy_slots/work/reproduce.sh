#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=../../.. OPENBLAS_NUM_THREADS=1
python_bin=../../.venv/bin/python
"$python_bin" work/local_bypass.py ../attempt_0599_ub_paired_routes_joint_copy_slots/work/transfer-24740.ir work/direct.ir
"$python_bin" -u work/stale_bypass.py 200 100 literal
"$python_bin" -u work/stale_bypass.py 2000 200 literal
"$python_bin" -u work/stale_bypass.py 200 250 producer
if [[ ${1:-} == full ]]; then
    "$python_bin" -u work/stale_bypass.py 24740 2000 producer
    "$python_bin" -u work/stale_bypass.py 24740 2000 literal
fi
bash ../attempt_0599_ub_paired_routes_joint_copy_slots/work/check.sh candidate/best_4x4.ir work/check-candidate

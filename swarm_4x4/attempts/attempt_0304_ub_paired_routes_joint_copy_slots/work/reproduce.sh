#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
py=../../.venv/bin/python
"$py" work/output_shear.py
for mode in expanded replace prefix donor; do
    "$py" work/output_shear.py "--$mode"
done
"$py" work/align_shear.py
"$py" work/slide_shear.py
"$py" work/slide_shear.py --full
"$py" work/audit_replace.py
for mode in probe expanded replace prefix donor align slide full_slide; do
    bash work/check.sh "work/$mode.ir" "work/check_$mode"
done
cmp work/control.ir candidate/best_4x4.ir

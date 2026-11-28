#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
py=../../.venv/bin/python
ir=candidate/best_4x4.ir
recipe=work/second.recipe
"$py" work/replay.py "$recipe" "$ir"
"$py" work/audit.py "$ir" "$recipe" 666
"$py" work/symbolic.py "$ir"
bash work/check.sh "$ir" work/check_final

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python=../../.venv/bin/python
"$python" work/shear.py | tee work/probe.log
"$python" work/shear.py --expanded | tee work/expanded.log
"$python" work/reverse_slots.py | tee work/reverse.log
for witness in probe expanded reverse; do
    bash work/check.sh "work/${witness}_best.ir" "work/check_${witness}" |
        tee "work/check_${witness}.log"
done

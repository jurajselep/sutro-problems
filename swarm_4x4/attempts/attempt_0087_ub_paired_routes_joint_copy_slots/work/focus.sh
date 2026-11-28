#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
for path in ../attempt_0079*/work/{packets220,cross7923,early7903,early7904,active_6_10_665}.ir ../attempt_0075*/work/exact_best*.ir; do
  if [[ -f "$path" ]]; then
    label="focus_$(basename "$path" .ir)"
    "$py" work/search.py "$path" all "$label" --width 3 --iterations 90 --cutoff 665 > "work/$label.log" 2>&1
  fi
done

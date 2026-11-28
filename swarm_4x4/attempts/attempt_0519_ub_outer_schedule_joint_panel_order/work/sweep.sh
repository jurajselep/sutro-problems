#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
read -ra panel < work/panel-all.txt
for id in 0503 0479 0454 0489; do
  paths=(../attempt_${id}_*/candidate/best_4x4.ir)
  timeout 62 "$py" work/grid.py --anchor "${paths[0]}" --panel "${panel[@]}" --radius 5 --batch 26 --rounds 15 --seconds 18 --workers 1 --output "work/wide-$id.ir" > "work/wide-$id.log" 2>&1 || echo "exit $?" >> "work/wide-$id.log"
done

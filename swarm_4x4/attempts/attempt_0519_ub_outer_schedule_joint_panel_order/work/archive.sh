#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
read -ra panel < work/panel-all.txt
while IFS= read -r path; do
  if [[ "$path" != ../attempt_* ]]; then
    continue
  fi
  id="${path#../attempt_}"
  id="${id%%_*}"
  if [[ -e "work/grid-$id.log" ]]; then
    continue
  fi
  timeout 12 ../../.venv/bin/python work/grid.py --anchor "$path" --panel "${panel[@]}" --radius 1 --vector --batch 20 --rounds 10 --seconds 3 --workers 1 --output "work/archive-$id.ir" > "work/archive-$id.log" 2>&1 || echo "exit $?" >> "work/archive-$id.log"
  if [[ -e "work/archive-$id.ir" ]]; then
    break
  fi
done < work/anchors.txt

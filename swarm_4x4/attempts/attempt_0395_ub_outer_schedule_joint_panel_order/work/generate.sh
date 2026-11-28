#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for i in $(seq 1 16); do
  ../../.venv/bin/python -u work/joint_paths.py --outputs 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 --band 2 --tiers 13 --fixed-slots --seconds 12 --price --price-only --expand 10 --column-pool fixed-pool.json --columns-per-output 24 >"work/generate-$i.log" 2>&1
  if rg -q 'projected 10 .*excluded True' "work/generate-$i.log"; then
    break
  fi
done

#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
run() {
  local name="$1"
  shift
  "$py" work/factored.py --output "$name.ir" "$@" > "work/$name.log" 2>&1
}
run changed-tie --band 1 --min-pressure --seconds 25 --workers 2
run restricted-cutoff --band 5 --cap 664 --tier-band 0 --seconds 22 --workers 2
run pair-full --band 4 --cap 664 --tier-band 12 --tiers 13 --seconds 30 --workers 2
run column0 --outputs 0,4,8,12 --band 3 --cap 664 --tiers 8 --seconds 35 --workers 2
run tail-balance --outputs 8,11,12,15 --balance 11 12 --band 4 --cap 664 --tiers 8 --seconds 35 --workers 2
run unrestricted --outputs 0,4 --free --cap 664 --tier-band 0 --tiers 8 --seconds 36 --workers 2

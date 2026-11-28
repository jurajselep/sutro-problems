#!/usr/bin/env bash
set -eu
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
py=../../.venv/bin/python
run() {
  local name="$1"
  shift
  "$py" work/factored.py --normalize --output "$name.ir" "$@" > "work/$name.log" 2>&1
}
run normal-pair --band 4 --cap 664 --tiers 13 --seconds 25 --workers 2
run normal-free --outputs 2,10 --free --cap 664 --tiers 8 --seconds 27 --workers 2
run normal-tie --outputs 2,10 --band 2 --cap 665 --tier-band 1 --seconds 24 --workers 2 --min-pressure
run normal-balanced-wider --outputs 8,11,12,15 --balance 11 12 --band 10 --cap 665 --tiers 8 --seconds 27 --workers 2
run normal-three --outputs 2,10,14 --band 2 --cap 664 --tiers 8 --seconds 24 --workers 2

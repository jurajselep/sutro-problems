#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
py=../../.venv/bin/python
export OPENBLAS_NUM_THREADS=1

build() {
  g++ -std=c++20 -O3 -march=native "work/$1.cpp" -o "work/$1"
}

case "${1:-probe}" in
  probe)
    build aperture
    work/aperture work/control.ir work/repro-probe 452 7 0 15000 12 2500
    "$py" -B work/audit.py work/repro-probe --allow-duplicate-layout-edges
    ;;
  relay)
    build relay
    work/relay work/control.ir work/repro-relay 452 14 1 130000 90 12000 1
    "$py" -B work/audit.py work/repro-relay --varying-copies
    ;;
  direct)
    build direct
    work/direct work/control.ir 20 3000000
    ;;
  near)
    build near
    work/near work/relay.irs work/repro-near.irs 452 45 1800
    "$py" -B work/near_audit.py --near work/repro-near.irs
    ;;
  *)
    printf 'usage: %s {probe|relay|direct|near}\n' "$0" >&2
    exit 2
    ;;
esac

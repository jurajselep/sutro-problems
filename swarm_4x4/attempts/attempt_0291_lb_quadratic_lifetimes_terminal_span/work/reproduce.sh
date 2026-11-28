#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH=../../..
python3 -B work/make_square_controls.py
python3 -B work/quotient_probe.py candidate/best_4x4.ir ../attempt_0125*/work/best_r25.ir \
  ../attempt_0277*/work/triple.ir ../attempt_0084*/work/sym_*.ir work/square*.ir work/low_square*.ir
python3 -B ../attempt_0225*/work/frontier_summary.py
bash work/check.sh
python3 -B work/make_fixture.py
LEAN_PATH="$PWD/work/olean" lean +leanprover/lean4:v4.36.0 work/Fixture.lean

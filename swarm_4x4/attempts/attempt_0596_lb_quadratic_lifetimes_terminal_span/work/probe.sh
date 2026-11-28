#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH=../../.. PYTHONDONTWRITEBYTECODE=1
../../.venv/bin/python work/tag_deadlines.py \
  candidate/best_4x4.ir \
  ../attempt_0415*/work/high_quadratic_graft.ir \
  ../attempt_0526*/work/square_control.ir \
  ../attempt_0527*/work/reordered_positive.ir \
  ../attempt_0112*/work/best_r25.ir --frontier

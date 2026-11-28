#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH="$(realpath ../../..)"
export PYTHONDONTWRITEBYTECODE=1
python3 work/graft.py
python3 work/duplicate_graft.py
python3 work/site_quotient.py --exact   candidate/best_4x4.ir work/high_quadratic_graft.ir work/duplicate_signatures.ir   ../attempt_0112*/work/best_r25.ir ../attempt_0404*/work/allocation*.ir   ../attempt_0365*/work/copied_recomputed.ir ../attempt_0351*/work/{incumbent,low}_{cancelled,coupled,dead}.ir
python3 work/frontier.py
bash work/check.sh gate

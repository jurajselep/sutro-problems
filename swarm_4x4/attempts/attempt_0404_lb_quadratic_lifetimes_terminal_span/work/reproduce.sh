#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH=../../..
export PYTHONDONTWRITEBYTECODE=1
python3 work/channel_probe.py candidate/best_4x4.ir ../attempt_0351_*/work/*.ir \
  ../attempt_0392_*/work/*.ir ../attempt_0337_*/work/witnesses/*.ir \
  ../attempt_0365_*/work/copied_recomputed.ir | tee work/barrier.log
../../.venv/bin/python work/pair_allocation.py \
  ../attempt_0337_*/work/witnesses/best_r25_Rhi13.ir | tee work/allocation.log
python3 work/frontier_check.py | tee work/frontier.log
bash work/check.sh gate | tee work/lean.log

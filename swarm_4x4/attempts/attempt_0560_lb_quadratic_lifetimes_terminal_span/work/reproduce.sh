#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH=../../.. PYTHONDONTWRITEBYTECODE=1
python=../../.venv/bin/python
controls=(
  candidate/best_4x4.ir
  ../attempt_0415*/work/high_quadratic_graft.ir
  ../attempt_0527*/work/reordered_positive.ir
  ../attempt_0112*/work/best_r25.ir
  ../attempt_0451*/work/strassen0_8402.ir
  ../attempt_0515*/work/forced_high_25.ir
)
"$python" work/mixed_control.py
"$python" work/probe.py "${controls[@]}" | tee work/probe.log
"$python" work/probe.py --all-cuts "${controls[@]:0:4}" >work/sweep.log
"$python" work/probe.py --fixture work/mixed_control.ir | tee work/mixed.log
"$python" work/frontier.py | tee work/frontier.log
bash work/check.sh gate | tee work/gate.log
export LEAN_PATH="$PWD/work/olean"
lean +leanprover/lean4:v4.36.0 work/Audit.lean
lean +leanprover/lean4:v4.36.0 work/Fixture_seven.lean
lean +leanprover/lean4:v4.36.0 work/MixedControl.lean

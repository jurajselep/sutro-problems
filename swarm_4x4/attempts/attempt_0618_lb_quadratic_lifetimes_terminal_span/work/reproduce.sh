#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH="$PWD/../../.."
controls=(candidate/best_4x4.ir ../attempt_0112*/work/best_r25.ir
  ../attempt_0487*/work/two_evictions.ir ../attempt_0541*/work/*.ir
  ../attempt_0560*/work/mixed_control.ir)
eviction=(../attempt_0487*/work/two_evictions.ir)
python3 work/recompute.py
python3 work/flow.py "${controls[@]}" > work/flow.json
python3 work/flow.py work/recompute.ir > work/recompute.json
cuts=(candidate/best_4x4.ir 13 candidate/best_4x4.ir 87 "${eviction[0]}" 4 work/recompute.ir 2)
python3 work/path_certificate.py "${cuts[@]}" > work/path_certificate.json
python3 work/prefix_sources.py "${cuts[@]}" > work/prefix-sources.log
../../.venv/bin/python work/joint_cut.py "${controls[@]}" work/recompute.ir > work/joint.log
../../.venv/bin/python work/allocate_r25.py "${controls[@]}" work/recompute.ir > work/r25-core.log
bash work/check.sh gate > work/gate.log
python3 work/emit_minor.py "${eviction[0]}" 4 work/ControlMinor.lean
python3 work/emit_minor.py work/recompute.ir 2 work/RecomputeMinor.lean
export LEAN_PATH="$PWD/work/olean"
lean +leanprover/lean4:v4.36.0 work/ControlMinor.lean > work/control-minor.log
lean +leanprover/lean4:v4.36.0 work/RecomputeMinor.lean > work/recompute-minor.log
lean +leanprover/lean4:v4.36.0 work/CostAudit.lean > work/cost-audit.log

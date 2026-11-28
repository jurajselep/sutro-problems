#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
controls=(
  candidate/best_4x4.ir
  ../../../matmul/submissions/best_667.ir
  ../attempt_0077*/work/*colored.ir
  ../attempt_0182*/work/{retain_once,recompute_cheap_pruned}.ir
)
../../.venv/bin/python work/joint_probe.py --all-windows "${controls[@]}" > work/joint_all.jsonl
python3 work/summarize.py work/joint_all.jsonl > work/joint_summary.log
../../.venv/bin/python work/check_joint.py > work/check_joint.log
bash work/build.sh > work/lean.log 2>&1

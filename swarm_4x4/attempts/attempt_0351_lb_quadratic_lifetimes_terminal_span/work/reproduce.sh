#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 work/make_controls.py
controls=(candidate/best_4x4.ir ../attempt_0337*/work/witnesses/*.ir
  ../attempt_{0277,0291,0303,0311,0325}_*/work/*.ir work/{incumbent,low}_*.ir)
PYTHONPATH=../../.. python3 work/transfer_probe.py "${controls[@]}" | tee work/barrier.log
PYTHONPATH=../../.. python3 work/transfer_probe.py --alternating "${controls[@]}" | tee work/alternating.log
bash work/check.sh | tee work/lean.log

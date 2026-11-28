#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
mkdir -p work/olean
cache=(../attempt_0196_*/work/replay/.lake/build/lib/lean)
cp -as --update=none "$(realpath "${cache[0]}")"/Matmul4x4 work/olean/
for module in Matmul4x4/Proofs/JointOperandWindows Matmul4x4/LowerBound; do
    output="work/olean/$module.olean"
    if [[ -L "$output" ]]; then
        rm "$output"
    fi
    work/lean.sh -o "$output" "candidate/lean/$module.lean"
done
work/lean.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
python3 work/joint_windows.py > work/joint_windows.json
python3 work/joint_windows.py candidate/best_4x4.ir --exit > work/joint_exit.json
python3 work/make_joint_certificate.py
work/lean.sh work/JointReplay.lean
PYTHONPATH=../../.. python3 work/recompute_control.py

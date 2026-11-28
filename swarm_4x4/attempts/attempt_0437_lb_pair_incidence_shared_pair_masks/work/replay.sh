#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bash work/check.sh
bash work/check.sh work/Audit.lean
target=work/olean/Matmul4x4/LowerBound.olean
if test -L "$target"; then unlink "$target"; fi
bash work/check.sh -o "$target" candidate/lean/Matmul4x4/LowerBound.lean
bash work/check.sh ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
python3 work/branch_probe.py

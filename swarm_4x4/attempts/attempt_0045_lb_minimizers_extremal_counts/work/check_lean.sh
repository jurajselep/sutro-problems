#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
export LEAN_PATH="$root/work/verified"
toolchain=+leanprover/lean4:v4.36.0
lean "$toolchain" --root="$root/candidate/lean" -o work/verified/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
lean "$toolchain" work/full-build/Matmul4x4/Locked/CheckGate.lean

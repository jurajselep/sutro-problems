#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
cached=(../../attempts/attempt_0196_*/work/replay/.lake/build/lib/lean)
cache=$(realpath "${cached[0]}")
mkdir -p work/olean/Matmul4x4/Proofs
ln -sfn "$cache/Matmul4x4/Locked" work/olean/Matmul4x4/Locked
export LEAN_PATH="$PWD/work/olean:$cache"
"$lean" --root=candidate/lean -o work/olean/Matmul4x4/Proofs/SignLift.olean \
  candidate/lean/Matmul4x4/Proofs/SignLift.lean
"$lean" work/Audit.lean
"$lean" work/ExpressionCarry.lean
LEAN_PATH="$cache" "$lean" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean

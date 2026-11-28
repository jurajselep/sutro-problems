#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=(../attempt_0196_*/work/replay/.lake/build/lib/lean)
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
mkdir -p work/olean
cp -as --update=none "$(realpath "${cache[0]}")"/Matmul4x4 work/olean/
export LEAN_PATH="$PWD/work/olean"
"$lean" -o work/olean/Matmul4x4/Proofs/RestrictedOutputPencil.olean candidate/lean/Matmul4x4/Proofs/RestrictedOutputPencil.lean
"$lean" work/Audit.lean
"$lean" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean

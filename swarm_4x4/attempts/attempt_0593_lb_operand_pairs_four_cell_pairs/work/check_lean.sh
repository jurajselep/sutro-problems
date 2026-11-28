#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=(../attempt_0196_*/work/replay/.lake/build/lib/lean)
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
mkdir -p work/olean
cp -as --update=none "$(realpath "${cache[0]}")"/Matmul4x4 work/olean/
export LEAN_PATH="$PWD/work/olean:$(realpath "${cache[0]}")"
"$lean" -o work/olean/Matmul4x4/Proofs/SharedOutputTags.olean candidate/lean/Matmul4x4/Proofs/SharedOutputTags.lean
"$lean" work/Audit.lean
lb_olean=work/olean/Matmul4x4/LowerBound.olean
if [[ -L "$lb_olean" ]]; then unlink "$lb_olean"; fi
"$lean" -o "$lb_olean" candidate/lean/Matmul4x4/LowerBound.lean
"$lean" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean

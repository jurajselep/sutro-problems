#!/bin/bash
set -eu
attempt=(../attempt_0196_*)
cache="${attempt[0]}/work/replay/.lake/build/lib/lean"
mkdir -p work/olean
cp -a --update=none "$cache/Matmul4x4" work/olean/
rm -f work/olean/Matmul4x4/LowerBound.olean
export LEAN_PATH="$PWD/work/olean"
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
"$lean" --root=candidate/lean -o work/olean/Matmul4x4/Proofs/LastCopyCharge.olean candidate/lean/Matmul4x4/Proofs/LastCopyCharge.lean
"$lean" --root=candidate/lean -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean
"$lean" work/Audit.lean
"$lean" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean

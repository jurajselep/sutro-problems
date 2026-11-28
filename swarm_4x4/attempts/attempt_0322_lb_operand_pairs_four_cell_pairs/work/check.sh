#!/bin/bash
set -eu
cache=$(echo ../../attempts/attempt_0196_*/work/replay/.lake/build/lib/lean)
if [ ! -f work/olean/Matmul4x4/Locked/Spec.olean ]; then
  mkdir -p work/olean
  cp -a "$cache/." work/olean/
fi
for module in CheapScan ResidentCut ProductWindowSpill; do
  bash work/lean.sh -o "work/olean/Matmul4x4/Proofs/$module.olean" \
    "candidate/lean/Matmul4x4/Proofs/$module.lean" >"work/$module.log" 2>&1
done
bash work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean >work/lower.log 2>&1
export LEAN_PATH="$PWD/work/olean"
lean_bin=/home/mnau/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
"$lean_bin" work/Audit.lean >work/audit.log 2>&1
"$lean_bin" work/CheckGate.lean >work/gate.log 2>&1

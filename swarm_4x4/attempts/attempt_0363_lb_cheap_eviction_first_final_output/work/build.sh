#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196_lb_minimizers_parallel_character_replay/work/replay/.lake/build/lib/lean/Matmul4x4)
mkdir -p work/olean/Matmul4x4/{Proofs,Locked}
for file in "$base"/Proofs/*.olean; do
  case "${file##*/}" in
    LoomisWhitney.olean|TwoFinalCuts.olean) continue ;;
  esac
  ln -sf "$file" work/olean/Matmul4x4/Proofs/
done
ln -sf "$base"/Locked/*.olean work/olean/Matmul4x4/Locked/
ln -sf "$base"/UpperBound.olean work/olean/Matmul4x4/
for name in LoomisWhitney TwoFinalCuts EntranceLoss FootprintCuts; do
  work/lean.sh -o "work/olean/Matmul4x4/Proofs/$name.olean" "candidate/lean/Matmul4x4/Proofs/$name.lean" > "work/$name.log" 2>&1
done
work/lean.sh -o work/olean/Matmul4x4/LowerBound.olean candidate/lean/Matmul4x4/LowerBound.lean > work/lower.log 2>&1
work/lean.sh work/CheckGate.lean | tee work/gate.log
work/lean.sh work/Audit.lean | tee work/audit.log

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../attempt_0602_lb_449_compact_proof_bounded_selector_certificate_replay/work/test/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$cache"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
mkdir -p work/olean/Matmul4x4/Proofs
for file in "$cache"/Matmul4x4/Proofs/*.olean; do
  name=${file##*/}
  if [[ $name != SlicedFinalCuts.olean && ! -e work/olean/Matmul4x4/Proofs/$name ]]; then
    ln -s "$file" "work/olean/Matmul4x4/Proofs/$name"
  fi
done
if [[ ! -e work/olean/Matmul4x4/Locked ]]; then
  ln -s "$cache/Matmul4x4/Locked" work/olean/Matmul4x4/Locked
fi
exec lean "$@"

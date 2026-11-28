#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196_lb_minimizers_parallel_character_replay/work/replay/.lake/build/lib/lean)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
if [[ ! -e work/olean/Matmul4x4/Locked/Spec.olean ]]; then
  for f in "$base"/Matmul4x4/{Locked,Proofs}/*.olean "$base"/Matmul4x4/UpperBound.olean; do
    path="work/olean/${f#"$base"/}"
    mkdir -p "$(dirname "$path")"
    ln -s "$f" "$path"
  done
fi
export LEAN_PATH="$PWD/work/olean"
exec lean --root=candidate/lean "$@"

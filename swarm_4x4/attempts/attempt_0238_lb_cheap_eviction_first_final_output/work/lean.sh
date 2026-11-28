#!/usr/bin/env bash
set -euo pipefail
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
cache=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$cache"
mkdir -p work/olean/Matmul4x4/{Locked,Proofs}
for f in "$cache"/Matmul4x4/{Locked,Proofs}/*.olean; do
  case "${f##*/}" in LoomisWhitney.olean|TwoFinalCuts.olean) continue ;; esac
  ln -sf "$f" "work/olean/${f#"$cache"/}"
done
exec lean --root=candidate/lean "$@"

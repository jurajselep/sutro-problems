#!/usr/bin/env bash
set -euo pipefail
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
old=$(realpath ../attempt_0238_lb_cheap_eviction_first_final_output/work/olean)
base=$(realpath ../attempt_0196_lb_minimizers_parallel_character_replay/work/replay/.lake/build/lib/lean)
for f in "$base"/Matmul4x4/{Locked,Proofs}/*.olean; do
  case "${f##*/}" in LoomisWhitney.olean|TwoFinalCuts.olean) continue ;; esac
  mkdir -p "work/olean/$(dirname "${f#"$base"/}")"
  ln -sf "$f" "work/olean/${f#"$base"/}"
done
for f in LoomisWhitney TwoFinalCuts; do
  if [[ ! -e "work/olean/Matmul4x4/Proofs/$f.olean" ]]; then
    ln -s "$old/Matmul4x4/Proofs/$f.olean" "work/olean/Matmul4x4/Proofs/$f.olean"
  fi
done
export LEAN_PATH="$PWD/work/olean"
exec lean --root=candidate/lean "$@"

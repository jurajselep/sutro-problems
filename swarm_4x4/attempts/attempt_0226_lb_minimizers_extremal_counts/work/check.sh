#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
cache=$(realpath ../../attempts/attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/obj:$cache"
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
for file in "$@"; do
  if [[ -L "work/obj/Matmul4x4/Proofs/$file.olean" ]]; then
    unlink "work/obj/Matmul4x4/Proofs/$file.olean"
  fi
  "$lean" -o "work/obj/Matmul4x4/Proofs/$file.olean" "candidate/lean/Matmul4x4/Proofs/$file.lean"
done

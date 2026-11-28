#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
cache=$(realpath ../../attempts/attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/bridge/obj:$cache"
for mod in "$@"; do
    if [[ -L "work/bridge/obj/Matmul4x4/Proofs/$mod.olean" ]]; then unlink "work/bridge/obj/Matmul4x4/Proofs/$mod.olean"; fi
    "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" -o "work/bridge/obj/Matmul4x4/Proofs/$mod.olean" "work/bridge/src/Matmul4x4/Proofs/$mod.lean"
done

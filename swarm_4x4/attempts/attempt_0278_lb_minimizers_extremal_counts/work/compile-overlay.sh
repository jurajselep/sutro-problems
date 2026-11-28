#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
cache=$(echo ../../attempts/attempt_0196_*/work/replay/.lake/build/lib/lean)
home_bin="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
export LEAN_PATH="$PWD/work/obj"
mkdir -p work/obj/Matmul4x4/Proofs
for module in "$@"; do
    "$home_bin/lean" --root=work/overlay -o "work/obj/Matmul4x4/Proofs/$module.olean" "work/overlay/Matmul4x4/Proofs/$module.lean"
done

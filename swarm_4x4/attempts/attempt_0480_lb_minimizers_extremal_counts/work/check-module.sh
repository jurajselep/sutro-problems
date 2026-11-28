#!/usr/bin/env bash
set -euo pipefail
base=$(realpath ../../attempts/attempt_0196_*/work/replay/.lake/build/lib/lean)
koszul=$(realpath ../../attempts/attempt_0463_*/work/olean)
export LEAN_PATH="$PWD/work/cache:$base:$koszul"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
for module in "$@"; do
  path="Matmul4x4/Proofs/$module.lean"
  lean --root=candidate/lean -o "work/cache/${path%.lean}.olean" "candidate/lean/$path"
done

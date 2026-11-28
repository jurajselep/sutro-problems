#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
cache=$(echo ../attempt_0100_lb_quadratic_lifetimes_*/work/clean-project/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$(realpath "$cache")"
mkdir -p work/olean/Matmul4x4/Proofs
exec lean +leanprover/lean4:v4.36.0 --root=candidate/lean "$@"

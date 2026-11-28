#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$(realpath ../attempt_0196_*/work/replay/.lake/build/lib/lean)
peer=$(realpath ../attempt_0540_*/work/cached)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
LEAN_PATH="$peer" lean work/RoundedSupply.lean
LEAN_PATH="$base" lean --root=candidate/lean candidate/lean/Matmul4x4/LowerBound.lean

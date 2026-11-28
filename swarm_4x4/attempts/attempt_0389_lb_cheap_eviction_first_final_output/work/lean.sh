#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$base"
mkdir -p work/olean/Matmul4x4/Proofs
exec lean --root=candidate/lean "$@"

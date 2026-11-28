#!/bin/bash
set -eu
cache=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/obj/Matmul4x4/Proofs
export LEAN_PATH="$PWD/work/obj:$cache"
exec lean +leanprover/lean4:v4.36.0 "$@"

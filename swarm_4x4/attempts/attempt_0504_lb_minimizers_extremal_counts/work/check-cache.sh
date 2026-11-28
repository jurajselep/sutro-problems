#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
frozen=$(realpath ../attempt_0196_*/work/replay/.lake/build/lib/lean)
counts=$(realpath ../attempt_0203_*/work/obj)
mixed=$(realpath ../attempt_0486_*/work/olean)
endpoint=$(realpath ../attempt_0490_*/work/obj)
sliced=$(realpath ../attempt_0488_*/work/olean)
head=$(realpath ../attempt_0487_*/work/olean)
export LEAN_PATH="$PWD/work/obj:$mixed:$sliced:$head:$endpoint:$counts:$frozen"
for module in "$@"; do
  if [[ -L "work/obj/Matmul4x4/$module.olean" ]]; then rm "work/obj/Matmul4x4/$module.olean"; fi
  lean -o "work/obj/Matmul4x4/$module.olean" "candidate/lean/Matmul4x4/$module.lean"
done

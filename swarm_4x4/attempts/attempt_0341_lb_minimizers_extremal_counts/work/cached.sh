#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
spill=$(realpath ../attempt_0322*/work/olean)
origin=$(realpath ../attempt_0323*/work/olean)
export LEAN_PATH="$PWD/work/objects"
mkdir -p "$LEAN_PATH/Matmul4x4/"{Proofs,Locked}
for root in "$base" "$origin" "$spill"; do
  for source in "$root"/Matmul4x4/*.olean "$root"/Matmul4x4/{Proofs,Locked}/*.olean; do
    [ -f "$source" ] || continue
    ln -snf "$source" "$LEAN_PATH/${source#"$root"/}"
  done
done
for m in "$@"; do
  target="$LEAN_PATH/Matmul4x4/$m.olean"
  rm -f "$target"
  lean --root=candidate/lean -o "$target" "candidate/lean/Matmul4x4/$m.lean"
done

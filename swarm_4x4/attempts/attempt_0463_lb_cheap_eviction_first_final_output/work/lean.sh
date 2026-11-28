#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$base"
mkdir -p work/olean/Matmul4x4/Proofs
for file in "$base"/Matmul4x4/{Proofs,Locked}/*.olean "$base"/Matmul4x4/UpperBound.olean; do
    rel=${file#"$base"/}
    mkdir -p "work/olean/$(dirname "$rel")"
    if [[ ! -e "work/olean/$rel" ]]; then ln -s "$file" "work/olean/$rel"; fi
done
exec lean --root=candidate/lean "$@"

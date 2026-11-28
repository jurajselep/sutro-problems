#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
base=$(realpath ../attempt_0196*/work/replay/.lake/build/lib/lean)
export LEAN_PATH="$PWD/work/olean:$base"
mkdir -p work/olean/Matmul4x4/Proofs
for f in "$base"/Matmul4x4/{Proofs,Locked}/*.olean "$base"/Matmul4x4/UpperBound.olean; do
    name=${f#"$base/"}
    mkdir -p "work/olean/$(dirname "$name")"
    if [[ ! -e "work/olean/$name" ]]; then ln -s "$f" "work/olean/$name"; fi
done
exec lean --root=candidate/lean "$@"

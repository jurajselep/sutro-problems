#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
cache=(../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean
cp -as --update=none "$PWD/${cache[0]}/." work/olean/
export LEAN_PATH="$PWD/work/olean"
compile() {
    local module="$1"
    local target="work/olean/Matmul4x4/$module.olean"
    if test -L "$target"; then unlink "$target"; fi
    lean +leanprover/lean4:v4.36.0 -o "$target" "candidate/lean/Matmul4x4/$module.lean"
}
compile Proofs/ParitySupport
compile Proofs/ExceptionalParityPath
compile LowerBound
lean +leanprover/lean4:v4.36.0 work/Audit.lean

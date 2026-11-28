#!/usr/bin/env bash
set -eu
cache=(../attempt_0196*/work/replay/.lake/build/lib/lean)
mkdir -p work/olean
cp -as --update=none "$PWD/${cache[0]}/." work/olean/
export LEAN_PATH="$PWD/work/olean"
lean=(lean +leanprover/lean4:v4.36.0)
if [[ ${1:-} == check ]]; then
  "${lean[@]}" work/Check.lean
  exit
fi
compile() {
  local module="$1"
  local target="work/olean/Matmul4x4/$module.olean"
  if test -L "$target"; then unlink "$target"; fi
  "${lean[@]}" -o "$target" "candidate/lean/Matmul4x4/$module.lean"
}
compile Proofs/StrictIncidence
compile Proofs/TaggedAdjacency
compile Proofs/SharedRankSlack
compile LowerBound
"${lean[@]}" work/Audit.lean

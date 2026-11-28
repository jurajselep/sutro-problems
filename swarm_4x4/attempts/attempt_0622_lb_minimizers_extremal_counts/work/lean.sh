#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lib="$PWD/work/lean"
caches=("$PWD"/../../attempts/attempt_0602_*/work/test/.lake/build/lib/lean)
cache=$(realpath "${caches[0]}")
while IFS= read -r -d '' src; do
  case "${src##*/}" in
    DependencyPaths.olean|RankLossResult.olean|PivotReadBands.olean|LowerBound.olean) continue ;;
  esac
  dest="$lib/${src#"$cache/"}"
  mkdir -p "$(dirname "$dest")"
  if [[ ! -e "$dest" ]]; then
    ln -s "$src" "$dest"
  fi
done < <(find "$cache" -name '*.olean' -print0)
export LEAN_PATH="$lib"
pin=+leanprover/lean4:v4.36.0
for mod in DependencyPaths RankLossResult PivotReadBands; do
  lean "$pin" -o "$lib/Matmul4x4/Proofs/$mod.olean" "candidate/lean/Matmul4x4/Proofs/$mod.lean"
done
lean "$pin" -o "$lib/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
lean "$pin" ../../lean_proj/Matmul4x4/Locked/CheckGate.lean
lean "$pin" work/Witness.lean

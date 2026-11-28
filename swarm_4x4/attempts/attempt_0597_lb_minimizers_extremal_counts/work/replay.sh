#!/usr/bin/env bash
set -euo pipefail
work=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
swarm=$(cd -- "$work/../../.." && pwd)
export PYTHONDONTWRITEBYTECODE=1
export TMPDIR="$work/tmp"
export XDG_CACHE_HOME="$work/tmp/cache"
"$swarm/.venv/bin/python" "$work/census.py"
if [[ ${1:-} == --verify ]]; then
  (cd "$work/.." && sha256sum -c work/census.sha256)
  "$swarm/.venv/bin/python" "$work/verify.py" --selectors --native
  cache=("$swarm"/attempts/attempt_0590_*/work/integrated/.lake/build/lib/lean)
  export LEAN_PATH="${cache[0]}"
  mkdir -p "$work/lean-lib/Matmul4x4/Proofs"
  lean +leanprover/lean4:v4.36.0 \
    -o "$work/lean-lib/Matmul4x4/Proofs/Floor449AddressCensus.olean" \
    "$work/../candidate/lean/Matmul4x4/Proofs/Floor449AddressCensus.lean"
  for directory in "${cache[0]}"/Matmul4x4 "${cache[0]}"/Matmul4x4/Proofs; do
    relative=${directory#"${cache[0]}"/}
    for module in "$directory"/*.olean; do
      target="$work/lean-lib/$relative/${module##*/}"
      if [[ ${module##*/} != LowerBound.olean && ! -e $target ]]; then
        ln -s "$module" "$target"
      fi
    done
  done
  ln -sfn "${cache[0]}/Matmul4x4/Locked" "$work/lean-lib/Matmul4x4/Locked"
  export LEAN_PATH="$work/lean-lib"
  if [[ -L "$work/lean-lib/Matmul4x4/LowerBound.olean" ]]; then
    unlink "$work/lean-lib/Matmul4x4/LowerBound.olean"
  fi
  lean +leanprover/lean4:v4.36.0 \
    -o "$work/lean-lib/Matmul4x4/LowerBound.olean" \
    "$work/../candidate/lean/Matmul4x4/LowerBound.lean"
  lean +leanprover/lean4:v4.36.0 "$swarm/lean_proj/Matmul4x4/Locked/CheckGate.lean"
fi

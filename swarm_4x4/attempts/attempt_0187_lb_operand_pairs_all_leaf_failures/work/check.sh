#!/usr/bin/env bash
# Usage: bash work/check.sh [path-to-base-Matmul4x4-compiled-library]
set -eu
cd "$(dirname "$0")/.."
base=${1:-$(realpath ../attempt_0140*/work/check)}
compiler=$(command -v lean)
toolchain=$(cat ../../lean_proj/lean-toolchain)
objects=$(mktemp -d)
trap 'rm -rf "$objects"' EXIT
python3 - "$base" "$objects" <<'PY'
from pathlib import Path
import sys
base, obj = map(Path, sys.argv[1:])
modules = {'SharedImageLeaf', 'ConnectedLeafBudget', 'NullConfinement', 'MatrixLeafBudget',
           'TaggedAdjacency', 'PhysicalCharacterBudget', 'InversePairingCharacter', 'AllLeafFailures'}
for src in base.rglob('*.olean'):
    if src.stem not in modules:
        target = obj / src.relative_to(base)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(src.resolve())
PY
export LEAN_PATH="$objects"
compile() {
    local source="$1"
    local module
    module=$(basename "$source" .lean)
    "$compiler" "+$toolchain" -j1 --root="$(realpath "$(dirname "$source")/../..")" -o "$objects/Matmul4x4/Proofs/$module.olean" "$source"
}
compile ../attempt_0172*/candidate/lean/Matmul4x4/Proofs/SharedImageLeaf.lean
compile ../attempt_0168*/candidate/lean/Matmul4x4/Proofs/ConnectedLeafBudget.lean
compile ../attempt_0172*/candidate/lean/Matmul4x4/Proofs/NullConfinement.lean
compile ../attempt_0172*/candidate/lean/Matmul4x4/Proofs/MatrixLeafBudget.lean
compile ../attempt_0167*/candidate/lean/Matmul4x4/Proofs/InversePairingCharacter.lean
compile ../attempt_0170*/candidate/lean/Matmul4x4/Proofs/TaggedAdjacency.lean
compile ../attempt_0170*/candidate/lean/Matmul4x4/Proofs/PhysicalCharacterBudget.lean
compile candidate/lean/Matmul4x4/Proofs/AllLeafFailures.lean
"$compiler" "+$toolchain" -j1 work/Axioms.lean

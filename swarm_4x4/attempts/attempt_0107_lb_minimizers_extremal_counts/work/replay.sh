#!/usr/bin/env bash
set -euo pipefail
root=$(realpath ../..)
dest=$(realpath work)/"$1"
mkdir "$dest"
cp "$root"/lean_proj/{lakefile.toml,lake-manifest.json,lean-toolchain,Matmul4x4.lean} "$dest/"
cp -r candidate/lean/Matmul4x4 "$dest/"
mkdir -p "$dest/Matmul4x4/Locked"
cp "$root"/lean_proj/Matmul4x4/Locked/{Spec,CheckGate}.lean "$dest/Matmul4x4/Locked/"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$root/scripts" python3 - "$dest" <<'PY'
from pathlib import Path
import sys
from ir_to_lean import emit_upper_bound_lean
emit_upper_bound_lean(Path("candidate/best_4x4.ir").read_text(),
                     str(Path(sys.argv[1]) / "Matmul4x4/UpperBound.lean"))
PY
cd "$dest"
lake build Matmul4x4

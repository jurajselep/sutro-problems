#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(realpath ../..)
project=$(mktemp -d "$PWD/work/clean-source.XXXXXX")
cp "$root"/lean_proj/{lakefile.toml,lean-toolchain,lake-manifest.json,Matmul4x4.lean} "$project/"
cp -r candidate/lean/Matmul4x4 "$project/"
mkdir "$project/Matmul4x4/Locked"
cp "$root"/lean_proj/Matmul4x4/Locked/{Spec.lean,CheckGate.lean} "$project/Matmul4x4/Locked/"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$root/scripts" python3 -c '
from pathlib import Path
from sys import argv
from ir_to_lean import emit_upper_bound_lean
emit_upper_bound_lean(Path(argv[1]).read_text(), argv[2])
' candidate/best_4x4.ir "$project/Matmul4x4/UpperBound.lean"
audit="$PWD/work/Audit.lean"
cd "$project"
lake build Matmul4x4
lake env lean "$audit"

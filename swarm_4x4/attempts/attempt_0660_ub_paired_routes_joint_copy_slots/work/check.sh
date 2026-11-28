#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
ir=${1:-candidate/best_4x4.ir}
build=${2:-work/lean}
mkdir -p "$build/Matmul4x4"
cp -a ../../lean_proj/.lake/build/lib/lean/Matmul4x4/Locked "$build/Matmul4x4/"
../../.venv/bin/python ../../scripts/ir_to_lean.py "$ir" "$build/Matmul4x4/UpperBound.lean"
export LEAN_PATH="$(realpath "$build"):$(realpath ../../lean_proj/.lake/build/lib/lean)"
toolchain=$(cat ../../lean_proj/lean-toolchain)
time lean "+$toolchain" --root="$build" -o "$build/Matmul4x4/UpperBound.olean" "$build/Matmul4x4/UpperBound.lean"
cat > "$build/Audit.lean" <<'LEAN'
import Matmul4x4.UpperBound
#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound
LEAN
lean "+$toolchain" --root="$build" "$build/Audit.lean"
../../.venv/bin/python - "$ir" <<'PY'
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import sys
spec=spec_from_file_location('locked_evaluator','../../.locked_eval/evaluator.py')
mod=module_from_spec(spec)
spec.loader.exec_module(mod)
mod.verify_golden_hashes()
print(mod.independent_verify_ir(Path(sys.argv[1]).read_text()))
PY

#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
root=$(realpath ../..)
ir=$(realpath "${1:-candidate/best_4x4.ir}")
check_dir=${2:-work/check}
mkdir -p "$check_dir"
"$root/.venv/bin/python" - "$root" "$ir" <<'PY'
import importlib.util
import json
from pathlib import Path
import sys
root, path = map(Path, sys.argv[1:])
spec = importlib.util.spec_from_file_location('evaluator', root/'.locked_eval/evaluator.py')
ev = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ev)
ev.verify_golden_hashes()
ir = path.read_text()
print(json.dumps(ev.independent_verify_ir(ir), sort_keys=True))
print('Canonical score:', ev.matmul.score_4x4(ir))
PY
"$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" "$ir" "$check_dir/UpperBound.lean"
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$check_dir/UpperBound.lean"
src=$(realpath "$check_dir/UpperBound.lean")
(
    cd "$root/lean_proj"
    LEAN_PATH="$root/lean_proj/.lake/build/lib/lean" lean --root="$(dirname "$src")" "$src"
)

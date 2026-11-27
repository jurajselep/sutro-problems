"""Verify the complete emitted IR and compile its generated upper-bound theorem."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

work = Path(__file__).resolve().parent
root = work.parents[2]
sys.path.insert(0, str(root / 'scripts'))
from ir_to_lean import emit_upper_bound_lean
spec = importlib.util.spec_from_file_location('locked_eval', root/'.locked_eval/evaluator.py')
ev = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ev)

source = Path(sys.argv[1])
ir = source.read_text()
check = ev.independent_verify_ir(ir)
print(json.dumps(check), flush=True)
assert check.get('ok') is True
out = work / f'Verified_{source.stem}.lean'
cost = emit_upper_bound_lean(ir, str(out))
with out.open('a') as f:
    f.write('\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n')
project = root/'lean_proj'
env = {**os.environ, 'LEAN_PATH': str(project/'.lake/build/lib/lean')}
subprocess.run(['lean', str(out)], cwd=project, env=env, check=True)
print(f'Kernel-checked generated upper bound at cost {cost}', flush=True)

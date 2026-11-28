import importlib.util
import json
from pathlib import Path
from time import monotonic

workspace = Path.cwd()
evaluator_path = workspace.parents[1] / '.locked_eval/evaluator.py'
spec = importlib.util.spec_from_file_location('locked_evaluator', evaluator_path)
evaluator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(evaluator)
start = monotonic()
try:
    print(json.dumps(evaluator.evaluate_lean_lb(
        workspace / 'candidate/lean', workspace / 'candidate/best_4x4.ir', timeout_sec=180)))
finally:
    print(f'elapsed_seconds={monotonic() - start:.2f}')

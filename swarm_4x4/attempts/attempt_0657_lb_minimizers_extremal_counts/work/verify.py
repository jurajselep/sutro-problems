"""Run the unmodified locked evaluator in an attempt-local temporary directory."""
import argparse
from pathlib import Path
import runpy
import sys
from time import monotonic
import json

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('lean', type=Path)
parser.add_argument('--timeout', type=int, default=120)
args = parser.parse_args()
mod = runpy.run_path(str(root.parents[1] / '.locked_eval/evaluator.py'))
t = monotonic()
try:
    result = mod['evaluate_lean_lb'](args.lean.resolve(), root/'candidate/best_4x4.ir',args.timeout)
except Exception as e:
    print(json.dumps(dict(error=str(e),wall_seconds=monotonic()-t)),flush=True)
    sys.exit(1)
print(json.dumps(dict(result, wall_seconds=monotonic()-t)),flush=True)

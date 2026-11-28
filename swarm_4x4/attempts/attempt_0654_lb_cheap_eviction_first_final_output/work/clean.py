import importlib.util
import json
import os
from pathlib import Path
from time import monotonic

root = Path(__file__).resolve().parents[1]
evaluator = root.parents[1] / ".locked_eval" / "evaluator.py"
spec = importlib.util.spec_from_file_location("locked_evaluator", evaluator)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
start = monotonic()
try:
    result = mod.evaluate_lean_lb(root / "candidate/lean", root / "candidate/best_4x4.ir",
                                 timeout_sec=int(os.getenv("DUAL_CLEAN_TIMEOUT", "120")))
except Exception as exc:
    print(json.dumps(dict(error=str(exc), wall_seconds=monotonic()-start)))
    raise
print(json.dumps(dict(result, wall_seconds=monotonic()-start)))

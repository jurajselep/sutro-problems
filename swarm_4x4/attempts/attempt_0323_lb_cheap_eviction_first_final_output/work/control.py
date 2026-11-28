"""Map the independently scored 665 trace into the version-credit replay."""
import runpy
import sys
from pathlib import Path

from residency import ROOT, replay

sys.path.insert(0, str(ROOT.parent))
from matmul import score_4x4

incumbent = runpy.run_path(str(next((ROOT / "attempts").glob(
    "attempt_0261*/work/ordered_residency.py"))))["incumbent"]
path = Path(__file__).resolve().parents[1] / "candidate" / "best_4x4.ir"
events, exits, inputs = incumbent(path)
events = [(op, dst, [a for a, value in sources], result.quadratic, final is not None)
          for op, dst, sources, result, final in events]
row, cost, masks, all_masks = replay(events, inputs, exits)
assert cost == score_4x4(path.read_text()) == 665
print(f"Incumbent cost {cost}, cheap occupancy {list(dict.fromkeys(masks))}, "
      f"full final-mask states {len(all_masks)}.")

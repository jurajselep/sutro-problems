"""Verify the ordered-rank overlay on the actual valid 665 witness."""
from pathlib import Path
import runpy
import sys

from ordered_rank import check
from ranked_projection import residency, SWARM, WORK

sys.path.insert(0, str(SWARM.parent))
from matmul import score_4x4

source = next((SWARM / "attempts").glob("attempt_0261*/work/ordered_residency.py"))
path = WORK.parent / "candidate" / "best_4x4.ir"
raw, exits, inputs = runpy.run_path(str(source))["incumbent"](path)
events = [(op, dst, [a for a, _ in sources], result.quadratic, final is not None)
          for op, dst, sources, result, final in raw]
row, cost, masks, output_masks = residency.replay(events, inputs, exits)
assert score_4x4(path.read_text()) == cost == 665 and row[9] == 12
record = dict(row=row, events=events, exits=exits, inputs=inputs)
assert all(check(record, mode) for mode in range(4))
print(f"665 valid control passes all four rank modes, Q4={row[5]}, masks={list(dict.fromkeys(masks))}.")

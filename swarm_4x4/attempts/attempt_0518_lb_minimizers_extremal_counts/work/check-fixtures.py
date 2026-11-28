"""Check both families of hypotheses against the same physical occurrences."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
attempts = Path(__file__).resolve().parents[2]
corridor_work = next(attempts.glob("attempt_0501_*/work"))
pivot_work = next(attempts.glob("attempt_0499_*/work"))
sys.path[:0] = [str(corridor_work), str(pivot_work)]
from rotation import Control, test
from pivot_probe import pivot_probe

for branch, origin, discard, old in (
    ("retention", 4, 6, 5), ("recomputation", 1, 2, 6)
):
    for double in (False, True):
        suffix = "double_cheap" if double else "high"
        path = corridor_work / f"rotation_{branch}_{suffix}.ir"
        control = Control(branch, origin, discard, 6, 8 if double else 7, old, 7, double)
        test(path, control, not double)
        pivot_probe(path)

for path in (pivot_work / "mixed_inplace.ir", Path("candidate/best_4x4.ir")):
    pivot_probe(path)

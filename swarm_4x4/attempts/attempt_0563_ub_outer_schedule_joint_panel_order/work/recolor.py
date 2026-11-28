"""Exact interval coloring of reconstructed inverse-reduction witnesses."""
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob("attempt_0075*/work"))))
import exact_alloc as ea

for filename in sys.argv[1:]:
    path = Path(filename)
    original = path.read_text()
    prog, _ = ea.parse_ir_to_ssa(original)
    peak = ea.extract_liveness_and_cliques(prog)[-1]
    max_tier = (peak+2)//2
    ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, max_tier+1))
    addresses, cost, exact = ea.solve_tier_exact(prog, max_tier=max_tier, time_limit=10)
    print(path, ea.verify_and_score_ir(original), cost, exact, peak, flush=True)
    if addresses:
        ir = ea.emit_ir_from_ssa(prog, addresses)
        assert ea.verify_and_score_ir(ir) == cost
        (WORK / f"{path.stem}-recolored.ir").write_text(ir)

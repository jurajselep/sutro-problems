"""Replay 108's early panel order with the two-hop B[3,1] route from 106."""
import hashlib
from pathlib import Path
import sys

work = Path(__file__).resolve().parent
sys.path.insert(0, str(next(work.parents[1].glob("attempt_0106_*")) / "work"))
from relay import ea, input_routes, trace

panel = work / "panel_108.ir"
assert hashlib.sha256(panel.read_bytes()).hexdigest() == "02346522729e32c940d6686ce67c084cbea1e4f3513782ac0814d4627ce05c01"
base, _ = ea.parse_ir_to_ssa(panel.read_text())
routed = trace(base,*input_routes(base),29,113,113,(1,2,2,2))
layout,score,exact = ea.solve_tier_exact(routed,max_tier=8,time_limit=2)
assert layout and exact and score==665
witness = ea.emit_ir_from_ssa(routed,layout)
assert ea.verify_and_score_ir(witness)==665
assert witness==(work/"panel_relay_665.ir").read_text()
print("Reproduced the combined panel and relay schedule, score 665.")

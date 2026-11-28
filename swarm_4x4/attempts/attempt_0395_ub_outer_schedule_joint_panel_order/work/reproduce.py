"""Rebuild the selected five-output balanced-tree witness from dispatch."""
from panel import WORK, Panel, ea

program,_ = ea.parse_ir_to_ssa((WORK/'control.ir').read_text())
panel = Panel(program,(0,4,8,12,13))
slots = [42,44,47,49,51,53,55,55,60,117,119,120,122,122,122]
merges = [(13,1,2),(4,1,2),(12,1,2),(0,2,4),(4,3,4),(12,3,4),
          (8,1,4),(8,2,5),(13,3,4),(13,7,8),(8,7,8),(4,7,8),
          (0,1,8),(0,6,9),(12,7,8)]
proposal = panel.build(slots,merges)
assigned,cost,exact = ea.solve_tier_exact(proposal,max_tier=8,time_limit=10)
assert assigned and exact and cost==665
ir = ea.emit_ir_from_ssa(proposal,assigned)
assert ea.verify_and_score_ir(ir)==cost
(WORK/'reproduced.ir').write_text(ir)
assert ir == (WORK.parent/'candidate'/'best_4x4.ir').read_text()
print('Reproduced candidate byte-for-byte at',cost)

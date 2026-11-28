"""Rebuild the retained witness from its timed tree column indices."""
import ast
from pathlib import Path

from grid import Grid, ea

work = Path(__file__).resolve().parent
witness = next(line for line in (work/'balanced.log').read_text().splitlines()
               if line.startswith('witness '))
chosen = ast.literal_eval(witness.split(' ',3)[3])
grid = Grid((work/'control.ir').read_text(), tuple(range(16)), (3,3,3), 1)
program = grid.emit(chosen)
placement,cost,optimal = ea.solve_tier_exact(program,max_tier=8,time_limit=8)
assert placement and cost==665 and optimal
ir = ea.emit_ir_from_ssa(program,placement)
assert ea.verify_and_score_ir(ir)==cost
(work/'reproduced.ir').write_text(ir)
assert ir==(work.parent/'candidate'/'best_4x4.ir').read_text()
print('Reproduced the retained 665 IR byte-for-byte')

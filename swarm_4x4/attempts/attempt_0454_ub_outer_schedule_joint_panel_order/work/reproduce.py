"""Regenerate the chosen panel witness from the dispatch trace."""
import json
from pathlib import Path

from beam import Panel, ea
from push import solve

WORK = Path(__file__).resolve().parent


def main():
    pg = ea.parse_ir_to_ssa((WORK/'control.ir').read_text())[0]
    witness = json.loads((WORK/'witness.json').read_text())
    panel = Panel(pg,witness['outputs'])
    out = panel.build(witness['slots'],witness['path'])
    assignment, score, exact = ea.solve_tier_exact(out,max_tier=8,time_limit=8)
    assert assignment and score==665 and exact
    ir = ea.emit_ir_from_ssa(out,assignment)
    assert ea.verify_and_score_ir(ir)==score
    (WORK/'reproduced.ir').write_text(solve(ir,200))


if __name__ == '__main__':
    main()

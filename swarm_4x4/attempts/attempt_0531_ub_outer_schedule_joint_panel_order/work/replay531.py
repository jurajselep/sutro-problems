"""Prove the fixed-trace coloring optimum and reproduce the candidate IR."""
from pathlib import Path
import sys

from panel531 import W, ops, base, ea, recolor, releases

order = tuple(map(int, Path(sys.argv[1]).read_text().split()))
score, optimal, ir = recolor(order, 15)
assert optimal and ir is not None
control, control_addresses = ea.parse_ir_to_ssa((W / "control.ir").read_text())
program, addresses = ea.parse_ir_to_ssa(ir)
for label, pg, phys in [("dispatch", control, control_addresses), ("witness", program, addresses)]:
    from collections import Counter
    breakdown = Counter()
    for op in pg.ops:
        breakdown[op.code] += sum(ea.addr_cost(phys[v]) for v in op.srcs)
    breakdown["exit"] = sum(ea.addr_cost(phys[v]) for v in pg.outputs)
    print(label, sum(breakdown.values()), dict(breakdown))
print("exact", score, "release", releases(order))
if len(sys.argv) > 2:
    Path(sys.argv[2]).write_text(ir)

from itertools import combinations, product
from pathlib import Path
import random
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[2].glob('attempts/attempt_0395*/work'))))
from panel import Panel, ea, signature

rng = random.Random(519)
pg = ea.parse_ir_to_ssa((WORK/'control.ir').read_text())[0]
best = (999, 9999)
for outputs in combinations(range(16), 2):
    panel = Panel(pg, outputs)
    proposals = []
    for shift in (0,-1,1):
        slots = panel.slots.copy()
        if shift:
            index = rng.randrange(len(slots))
            slots[index] = min(len(panel.fixed), max(0, slots[index]+shift))
            slots.sort()
        for area, route in panel.paths(slots, {c:1 for c in outputs}):
            if all(signature(route,c)==signature(panel.original,c) for c in outputs):
                continue
            proposals.append((area+rng.random(), slots, route))
    for area, slots, route in sorted(proposals)[:2]:
        out = panel.build(slots, route)
        placement, cost, exact = ea.solve_tier_exact(out, max_tier=8, time_limit=0.8)
        print('trial', outputs, cost, exact, flush=True)
        if placement and (cost,area)<best:
            best = cost,area
            ir = ea.emit_ir_from_ssa(out,placement)
            assert ea.verify_and_score_ir(ir)==cost
            (WORK/'pilot.ir').write_text(ir)
            print('best', outputs, cost, exact, area, slots, route, flush=True)

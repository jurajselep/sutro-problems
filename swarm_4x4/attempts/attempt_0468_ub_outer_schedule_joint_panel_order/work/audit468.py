"""Reproduce the selected order and report its input homes and live spans."""
from pathlib import Path

from panel468 import W, base, ea, ops, recolor, releases

order = tuple(map(int,(W/'selected.order').read_text().split()))
assert sorted(order) == list(range(len(ops)))
cost, exact, result = recolor(order, 20)
assert exact and result
proposal = (W.parent/'candidate'/'best_4x4.ir').read_text()
assert result == proposal
print('REPRODUCED',cost,'RELEASES',releases(order))
for name, ir in (('dispatch',(W/'control.ir').read_text()),('proposal',result)):
    pg, addresses = ea.parse_ir_to_ssa(ir)
    _, birth, end, _, _, peak = ea.extract_liveness_and_cliques(pg)
    changed = [(i, addresses[i], ea.addr_cost(addresses[i]), end[i]-1)
               for i in range(32) if end[i] < 32]
    print(name, 'PEAK',peak,'TOTAL SPAN',sum(e-b for b,e in zip(birth,end)),
          'EARLY INPUT ID, ADDRESS, TIER, LAST READ',changed)

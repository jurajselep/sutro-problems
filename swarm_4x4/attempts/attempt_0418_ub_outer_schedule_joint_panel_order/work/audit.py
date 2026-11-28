"""Replay the recorded cuts and exact allocation for the nominated schedule."""
import json
from pathlib import Path
import sys

from slide import Trace, WORK, mask, members
from shuffle import ea
from shuffle_exact import Allocation

record = json.loads(Path(sys.argv[1]).read_text())
trace = Trace((WORK/'control.ir').read_text())
order = record['order']
pos = {i:k for k,i in enumerate(order)}
assert sorted(order) == list(trace.order)
assert all(pos[p]<pos[i] for i in order for p in members(trace.pred[i]))
groups = [record['lo'],record['hi']] if 'lo' in record else [record]
moved = set()
for group in groups:
    cut = group['cut']
    region = mask(group['region'])
    crossed = mask(i for i in group['region'] if (i<cut)!=(pos[i]<cut))
    assert crossed==mask(group.get('crossed',group['region']))
    separator = trace.boundary_at(crossed,cut)
    assert list(members(separator))==group['separator']
    for i in members(crossed):
        for v in trace.ops[i].srcs:
            assert separator>>v&1 or region>>(trace.prod.get(v,trace.n))&1
    moved.update(group['region'])
    print('gap',cut,'region',[(i,pos[i]) for i in group['region']],
          'separator',[(v,trace.sem[v]) for v in group['separator']])
region = mask(moved)
reached = region & -region
while True:
    larger = reached
    for i in members(reached):
        larger |= trace.neighbors[i] & region
    if larger == reached:
        break
    reached = larger
assert reached == region
assert [i for i in order if i not in moved] == [i for i in trace.order if i not in moved]
for target in [record['target']]+([record['other']] if 'other' in record else []):
    p,q = target
    assert pos[q]-pos[p] < q-p
    print('target',trace.sem[trace.ops[p].dest], 'span',q-p,'->',pos[q]-pos[p])
cost, ir, tiers = trace.exact(order,True)
assert ir is not None and cost==record['score']
supplied = Path(sys.argv[2]).read_text()
expected, _ = ea.parse_ir_to_ssa(ir)
observed, _ = ea.parse_ir_to_ssa(supplied)
assert expected.ops==observed.ops and expected.outputs==observed.outputs
assert ea.verify_and_score_ir(supplied)==cost
candidate = Trace(supplied)
peak = ea.extract_liveness_and_cliques(candidate.pg)[-1]
floor, _ = Allocation(candidate).floor(candidate.live)
assert floor==cost
print('peak live',peak,'exact tiers',tiers,'cost',cost,'integer-priced floor',floor)
for label,raw in [('dispatch',(WORK/'control.ir').read_text()),('candidate',supplied)]:
    pg,addresses = ea.parse_ir_to_ssa(raw)
    charges = {code: sum(ea.addr_cost(addresses[v]) for op in pg.ops if op.code==code for v in op.srcs)
               for code in ('mul','add','copy')}
    charges['exit'] = sum(ea.addr_cost(addresses[v]) for v in pg.outputs)
    print(label,charges)

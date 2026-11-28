"""Verify the connected DAG splice, live separator and exact fixed-trace cost."""
import json
from pathlib import Path
import sys

from seam import W, ROOT, allocate, base, connected, ea, identity, ops, separator, source, tags, users, valid

sys.path.insert(0, str(next(ROOT.glob('attempts/attempt_0316*/work'))))
from pricing import price

record = json.loads(Path(sys.argv[1]).read_text())
proposal = Path(sys.argv[2]).read_text()
order = tuple(record['order'])
region = set(record['region'])
assert sorted(order) == list(identity) and valid(order) and connected(region)
assert [i for i in order if i not in region] == [i for i in identity if i not in region]
index = {i:j for j,i in enumerate(order)}
a,b = record['target']
assert b-a-(index[b]-index[a]) == record['improvement'] > 0
print('Region',[(i,index[i],tags[ops[i].dest]) for i in sorted(region)])
print('Partial',tags[ops[a].dest],b-a,'->',index[b]-index[a])
print('External inputs',[(v,source.get(v),tags[v]) for v in record['separator']])

def live_at(cut):
    pg, _ = ea.parse_ir_to_ssa((W/'control.ir').read_text())
    _, birth, end, *_ = ea.extract_liveness_and_cliques(pg)
    return {v for v in range(len(birth)) if birth[v] <= cut < end[v]}

assert record['separator'] == separator(region)
if 'live_out_separator' in record:
    cut = record['cut']
    live_out = {ops[i].dest for i in region if users[i] - region or ops[i].dest in base.outputs}
    assert live_out == set(record['live_out_separator']) and live_out <= live_at(cut)
    assert all(i < cut <= index[i] for i in region)

for cut in range(len(ops)):
    crossed = {i for i in region if i >= cut > index[i]}
    if len(crossed)<2 or not connected(crossed):
        continue
    border = {v for i in crossed for v in ops[i].srcs if source.get(v) not in crossed}
    if border <= live_at(cut):
        print('Crossed cut',cut,'advanced nodes',sorted(crossed),'live separator',
              [(source.get(v),tags[v]) for v in sorted(border)])
for cut in range(len(ops)):
    crossed = {i for i in region if i < cut <= index[i]}
    if len(crossed)<2 or not connected(crossed):
        continue
    border = {ops[i].dest for i in crossed if users[i] - crossed or ops[i].dest in base.outputs}
    if border <= live_at(cut):
        print('Crossed cut',cut,'delayed nodes',sorted(crossed),'live-out separator',
              [(source[v],tags[v]) for v in sorted(border)])
cost, optimal, ir = allocate(order,8)
assert optimal and cost==record['score'] and ea.verify_and_score_ir(proposal)==cost
expected, _ = ea.parse_ir_to_ssa(ir)
observed, _ = ea.parse_ir_to_ssa(proposal)
assert expected.ops == observed.ops and expected.outputs == observed.outputs
_, _, _, reads, cliques, peak = ea.extract_liveness_and_cliques(observed)
tiers = (peak+2)//2
floor, _, _ = price(reads,{sum(1<<v for v in c):list(range(1,2*tiers,2)) for c in cliques})
print('Exact fixed-trace cost',cost,'integer price lower bound',floor/1024,'tiers',tiers,'peak',peak)
for label,raw in [('dispatch',(W/'control.ir').read_text()),('candidate',proposal)]:
    pg, phys = ea.parse_ir_to_ssa(raw)
    charges = {code:sum(ea.addr_cost(phys[v]) for op in pg.ops if op.code==code for v in op.srcs)
               for code in ('mul','add','copy')}
    charges['exit'] = sum(ea.addr_cost(phys[v]) for v in pg.outputs)
    print(label,charges)

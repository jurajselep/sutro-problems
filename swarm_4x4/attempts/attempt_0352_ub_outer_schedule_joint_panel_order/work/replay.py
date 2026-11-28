"""Replay a recorded shuffle through all relevant address tiers."""
import argparse
import json
from pathlib import Path
from shuffle import Trace, WORK, ea, mask, members

parser = argparse.ArgumentParser()
parser.add_argument('record', type=Path)
parser.add_argument('--anchor', type=Path, default=WORK/'control.ir')
parser.add_argument('--out', type=Path)
parser.add_argument('--check', type=Path)
args = parser.parse_args()
trace = Trace(args.anchor.read_text())
record = json.loads(args.record.read_text())
order = record['order']
assert sorted(order) == list(trace.order)
for i, op in enumerate(order):
    assert not trace.pred[op] & ~sum(1 << p for p in order[:i])
p, q = record['target']
print('target', trace.sem[trace.ops[p].dest], 'gap span', q-p, '->', order.index(q)-order.index(p))
print('region gate positions', {p:order.index(p) for p in record['region']})
cut = record['cut']
region = set(record['region'])
assert [i for i in order if i not in region] == [i for i in trace.order if i not in region]
crossed = {i for i in region if (i<cut) != (order.index(i)<cut)}
assert crossed == set(record['crossed'])
reached = {next(iter(crossed))}
while True:
    reachable = reached | {i for i in crossed if trace.neighbors[i] & mask(reached)}
    if reachable == reached:
        break
    reached = reachable
assert reached == crossed and len(crossed) >= 2
assert list(members(trace.boundary_at(mask(crossed),cut))) == record['separator']
assert order.index(q)-order.index(p) == record['span'] < q-p
print('separator at original gap', cut, [(v,trace.sem[v]) for v in record['separator']])
cost, ir, tiers = trace.exact(order, True)
assert ir is not None and cost <= record['score']
print('exact cost',cost,'tiers',tiers)
if args.out:
    args.out.write_text(ir)
if args.check:
    supplied = args.check.read_text()
    expected, _ = ea.parse_ir_to_ssa(ir)
    observed, _ = ea.parse_ir_to_ssa(supplied)
    assert expected.ops == observed.ops and expected.outputs == observed.outputs
    assert ea.verify_and_score_ir(supplied) == cost
    print('candidate matches the replayed dependency DAG, schedule and optimal cost')

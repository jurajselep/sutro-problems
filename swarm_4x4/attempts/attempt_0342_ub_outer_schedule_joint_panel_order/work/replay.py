"""Recolor a saved mixed schedule with all needed tiers and check the proposal."""
import argparse
from collections import Counter
from pathlib import Path

import probe

def totals(pg,addresses):
    costs = Counter()
    for op in pg.ops:
        costs[op.code] += sum(probe.a.addr_cost(addresses[v]) for v in op.srcs)
    costs['exit'] = sum(probe.a.addr_cost(addresses[v]) for v in pg.outputs)
    return dict(costs)

if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('order',type=Path)
    ap.add_argument('seam',type=int)
    ap.add_argument('--out',type=Path)
    args=ap.parse_args()
    order = tuple(map(int,args.order.read_text().split()))
    assert sorted(order) == list(probe.identity)
    pos = {i:p for p,i in enumerate(order)}
    assert all(pos[d]<pos[i] for i in order for d in probe.deps[i])
    left,right = [set(p) for p in probe.panels[args.seam:args.seam+2]]
    sides = [i in left for i in order if i in left or i in right]
    assert sum(a!=b for a,b in zip(sides,sides[1:]))>=2
    early = probe.release(order)
    assert early
    changed = [p for p,i in enumerate(order) if i!=p]
    print('WINDOW',min(changed),max(changed)+1,'RELEASE',early)
    print('PANEL', [i for i in order if i in left or i in right])
    score,exact,ir = probe.solve(order,limit=20,unrestricted=True)
    assert ir is not None and exact
    peak = probe.a.extract_liveness_and_cliques(probe.trace(order))[-1]
    print('UNRESTRICTED OPTIMUM',score,'peak',peak,'tiers',(peak+2)//2)
    print('CONTROL',totals(probe.base,probe.addresses))
    print('PROPOSAL',totals(*probe.a.parse_ir_to_ssa(ir)))
    if args.out:
        args.out.write_text(ir)

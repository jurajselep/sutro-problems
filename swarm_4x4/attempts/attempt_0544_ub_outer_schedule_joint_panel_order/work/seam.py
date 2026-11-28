"""Exact coloring for connected regions spliced through operand readiness cuts."""
from collections import Counter
from itertools import combinations
import json
import os
from pathlib import Path
import random
import sys

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
sys.path[:0] = [str(ROOT.parent), str(next(ROOT.glob('attempts/attempt_0075*/work')))]
import exact_alloc as ea

control = Path(os.environ.get('SEPARATOR_CONTROL', W / 'control.ir'))
base, _ = ea.parse_ir_to_ssa(control.read_text())
ops = base.ops
tags = ea.decompile_semantics(base)
source = {o.dest: i for i, o in enumerate(ops)}
deps = [{source[v] for v in o.srcs if v in source} for o in ops]
users = [{j for j, d in enumerate(deps) if i in d} for i in range(len(ops))]
identity = tuple(range(len(ops)))
targets = [(i, j) for i,o in enumerate(ops) if o.code == 'add'
           for j in users[i] if j-i >= 20]

def allocate(order, seconds=0.65):
    rank = {i: j for j, i in enumerate(order)}
    assert all(rank[p] < rank[i] for i in order for p in deps[i])
    pg = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
    peak = ea.extract_liveness_and_cliques(pg)[-1]
    cap = (peak+2)//2
    ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1,cap+1))
    addresses, cost, exact = ea.solve_tier_exact(pg, max_tier=cap, time_limit=seconds)
    ir = ea.emit_ir_from_ssa(pg, addresses) if addresses else None
    if ir:
        assert ea.verify_and_score_ir(ir) == cost
    return cost, exact, ir


def separator(region):
    return sorted({v for i in region for v in ops[i].srcs if source.get(v) not in region})

def connected(region):
    reached = {min(region)}
    while True:
        larger = reached | (region & set().union(*(deps[i] | users[i] for i in reached)))
        if reached == larger:
            return reached == region
        reached = larger

def splice(order, region, positions):
    slots = dict(zip(positions, region))
    rest = iter(i for i in order if i not in region)
    return tuple(slots[i] if i in slots else next(rest) for i in identity)

def valid(order):
    index = {i:j for j,i in enumerate(order)}
    return all(index[p] < index[i] for i in order for p in deps[i])

def scan(name, proposals, seconds=.65):
    counts, seen = Counter(), set()
    best = (float('inf'), 0)
    for order, region, (a,b), cut in proposals:
        if order in seen or not valid(order):
            continue
        index = {i:j for j,i in enumerate(order)}
        improvement = b-a-(index[b]-index[a])
        if improvement <= 0 or not connected(set(region)):
            continue
        seen.add(order)
        cost, exact, ir = allocate(order, seconds)
        counts[cost, exact] += 1
        boundary = separator(set(region))
        print(cost, exact, improvement, cut, region, [index[i] for i in region], a,b,flush=True)
        merit = (cost, -improvement)
        if ir and exact and merit < best:
            best = merit
            rec = dict(order=order, region=region, target=[a,b], cut=cut, separator=boundary,
                       score=cost, improvement=improvement)
            (W / f'{name}.json').write_text(json.dumps(rec) + '\n')
            (W / f'{name}.ir').write_text(ir)
            print('BEST',merit,flush=True)
    print('DONE',len(seen),sorted(counts.items()),flush=True)

def pilot():
    for a,b in [(74,107),(68,126),(58,136),(55,130),(62,134)]:
        p, = deps[b]-{a}
        stages = sorted(deps[p])
        s = stages[-1]
        for r in [(p,b),(s,p,b)]:
            for shift in (0,1,2,3):
                cut = s+1
                start = s+shift-(len(r)==3)
                positions = tuple(range(start,start+len(r)))
                yield splice(identity,r,positions),r,(a,b),cut

if __name__ == '__main__':
    scan('pilot',pilot())

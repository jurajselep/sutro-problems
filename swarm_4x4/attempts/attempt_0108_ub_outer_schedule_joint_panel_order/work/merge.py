"""Exhaust stable product interleavings at one consecutive pair of columns."""
import argparse
from collections import Counter, defaultdict
import heapq
from itertools import combinations, permutations
import random
import time

from interchange import W, ea, ops, base, groups, uses, sem, index

def topological(lo, hi, product_order, policy):
    span = range(lo,hi)
    outgoing = defaultdict(set)
    incoming = defaultdict(int)
    for i in span:
        for src in ops[i].srcs:
            dep = index.get(src, -1)
            if dep >= lo:
                outgoing[dep].add(i)
    for a,b in zip(product_order,product_order[1:]):
        outgoing[a].add(b)
    for successors in outgoing.values():
        for node in successors:
            incoming[node] += 1
    product_rank = {node:rank for rank,node in enumerate(product_order)}
    # Give each nonproduct its original position, or pull copies to first use
    # and prioritize reductions that have become ready.
    priority = {i:i for i in span}
    if policy != 'original':
        slots = sorted(product_order)
        priority.update({i:slots[rank] for i,rank in product_rank.items()})
        if policy == 'eager':
            for i in span:
                if ops[i].code == 'add':
                    priority[i] = -len(uses[ops[i].dest])
        for i in reversed(span):
            if ops[i].code == 'copy' and outgoing[i]:
                priority[i] = min(priority[x] for x in outgoing[i])
    ready = [(priority[i],i) for i in span if not incoming[i]]
    heapq.heapify(ready)
    inside = []
    while ready:
        _, node = heapq.heappop(ready)
        inside.append(node)
        for successor in outgoing[node]:
            incoming[successor] -= 1
            if not incoming[successor]:
                heapq.heappush(ready,(priority[successor],successor))
    assert len(inside) == hi-lo
    return [*range(lo),*inside,*range(hi,len(ops))]

def released(order):
    positions = {i:p for p,i in enumerate(order)}
    return [(tag,max(steps),max(positions[i] for i in steps))
            for tag,steps in semantic_uses.items()
            if max(positions[i] for i in steps) < max(steps)]

semantic_uses = defaultdict(list)
for value, steps in uses.items():
    if sem[value][0] in ('A','B'):
        semantic_uses[sem[value]].extend(steps)
assert all(sum(ops[i].code == 'mul' for i in steps) == 4
           for steps in semantic_uses.values())

def run(args):
    rng = random.Random(108)
    tasks = []
    for g,(left,right) in enumerate(zip(groups,groups[1:])):
        lo = left[0]
        if lo>0 and ops[lo-1].code == 'copy':
            lo -= 1
        hi = groups[g+2][0] if g+2<len(groups) else len(ops)
        if hi>right[-1]+1 and ops[hi-1].code == 'copy':
            hi -= 1
        if args.family == 'stable':
            patterns = []
            for belong_left in combinations(range(8),4):
                a,b = iter(left),iter(right)
                patterns.append([next(a if slot in belong_left else b) for slot in range(8)])
        else:
            get_row = lambda i: sem[ops[i].dest][1]//4
            lookup = [{get_row(i):i for i in panel} for panel in (left,right)]
            patterns = [[lookup[panel][row] for row in rows for panel in sides]
                        for rows in permutations(range(4)) for sides in [(0,1),(1,0)]]
        for product_order in patterns:
            if product_order == left+right:
                continue
            for policy in ('original','staged','eager'):
                tasks.append((g,lo,hi,product_order,policy))
    rng.shuffle(tasks)
    seen = set()
    stats = Counter()
    best = 10**9
    deadline = time.monotonic()+args.seconds
    for g,lo,hi,products,policy in tasks:
        if time.monotonic()>=deadline:
            break
        order = topological(lo,hi,products,policy)
        release = released(order)
        if not release or tuple(order) in seen:
            continue
        seen.add(tuple(order))
        trace = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order],base.outputs))
        alloc, score, exact = ea.solve_tier_exact(trace,max_tier=7,time_limit=1)
        stats['optimal' if exact else 'unresolved'] += 1
        if alloc:
            ir = ea.emit_ir_from_ssa(trace,alloc)
            assert ea.verify_and_score_ir(ir)==score
            stats[score] += 1
            if score<best:
                best=score
                (W/f'merge_{args.family}_best.ir').write_text(ir)
                print('best',score,'boundary',g,'product order',products,
                      'policy',policy,'earlier four-use inputs',release,
                      'optimal',exact,flush=True)
        if len(seen)%200==0:
            print('progress',len(seen),'best',best,flush=True)
    print('done',len(seen),'best',best,'optimal',stats['optimal'],'unresolved',
          stats['unresolved'],'ties',stats[665],flush=True)

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--family',choices=['row','stable'],default='stable')
    p.add_argument('--seconds',type=int,default=120)
    run(p.parse_args())

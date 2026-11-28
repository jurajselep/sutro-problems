"""Move a dependency-closed packet to one side of an incumbent column seam."""
import glob
import itertools
import random
import sys
from collections import Counter, defaultdict
from pathlib import Path

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[2]
sys.path[:0] = [str(ROOT.parent), glob.glob(str(ROOT / 'attempts/attempt_0075*/work'))[0]]
import exact_alloc as a

base, addresses = a.parse_ir_to_ssa((WORK / 'control.ir').read_text())
ops = base.ops
tags = a.decompile_semantics(base)
producer = {op.dest: i for i, op in enumerate(ops)}
deps = [set(producer[s] for s in o.srcs if s in producer) for o in ops]
products = [i for i, o in enumerate(ops) if o.code == 'mul']
panels = [products[i:i+4] for i in range(0,64,4)]
uses = defaultdict(list)
for i, o in enumerate(ops):
    for s in o.srcs:
        if tags[s][0] in ('A','B'):
            uses[tags[s]].append(i)
identity = tuple(range(len(ops)))

def release(order):
    pos = {gate: i for i, gate in enumerate(order)}
    return [(tag, max(reads), last) for tag, reads in sorted(uses.items())
            if sum(ops[i].code == 'mul' for i in reads) == 4
            and (last := max(pos[i] for i in reads)) < max(reads)]

def lift(cut, seeds):
    packet = set(seeds)
    for i in sorted(range(cut, len(ops)), reverse=True):
        if i in packet:
            packet.update(d for d in deps[i] if d >= cut)
    return identity[:cut] + tuple(sorted(packet)) + tuple(i for i in identity[cut:] if i not in packet)

def trace(order):
    return a.canonicalize_ssa(a.SSAProgram([ops[i] for i in order],base.outputs))

def solve(order, limit=.9, unrestricted=False):
    p = trace(order)
    peak = a.extract_liveness_and_cliques(p)[-1]
    tiers = (peak+2)//2 if unrestricted else 7
    a.TIER_CAPS_8 = tuple(2*t-1 for t in range(1,tiers+1))
    addr,cost,exact = a.solve_tier_exact(p,max_tier=tiers,time_limit=limit)
    if not addr:
        return cost, exact, None
    ir = a.emit_ir_from_ssa(p,addr)
    assert a.verify_and_score_ir(ir) == cost
    return cost, exact, ir

def pilot():
    for cut in (121,122,123,124,125):
        for seeds in ((129,), (129,130), (128,129), (128,129,130)):
            yield (14,cut,seeds), lift(cut,seeds)

def closures():
    options = []
    for seam in range(15):
        left, right = panels[seam:seam+2]
        lo = left[0]+1
        hi = right[-1]+1
        while hi < len(ops) and ops[hi].code == 'add':
            hi += 1
        for size in range(1,4):
            for strip in itertools.combinations(right,size):
                outputs = {tags[ops[i].dest][1] for i in strip}
                children = [i for i in range(right[0]+1,hi)
                            if ops[i].code == 'add' and tags[ops[i].dest][1] in outputs]
                for cut in range(lo,left[-1]+1):
                    for n in range(len(children)+1):
                        seeds = strip+tuple(children[:n])
                        order = lift(cut,seeds)
                        if order[hi:] == identity[hi:]:
                            options.append(((seam,cut,seeds), order))
    random.Random(342).shuffle(options)
    yield from options

def delays():
    options = []
    for seam in range(15):
        left, right = panels[seam:seam+2]
        gates = range(left[0],right[-1]+1)
        for size in (1,2):
            for roots in itertools.combinations(left[1:],size):
                for cut in range(right[0]+1,right[-1]+2):
                    packet = set(roots)
                    for i in gates:
                        if i < cut and deps[i] & packet:
                            packet.add(i)
                    order = (tuple(i for i in identity[:cut] if i not in packet)
                             + tuple(sorted(packet)) + identity[cut:])
                    interleaved = any(order.index(r) < order.index(l) for r in right for l in left)
                    if interleaved:
                        options.append(((seam,cut,roots),order))
    random.Random(342).shuffle(options)
    yield from options

def scan(family):
    seen = set()
    counts = Counter()
    best = (float('inf'),0)
    for info,order in globals()[family]():
        releases = release(order)
        if not releases or order in seen:
            continue
        seen.add(order)
        cost,exact,ir = solve(order, unrestricted=True)
        counts[(cost,exact)] += 1
        print('probe',info,cost,exact,flush=True)
        if ir is None:
            continue
        merit = (cost,-max(old-new for _,old,new in releases))
        if merit < best:
            best = merit
            (WORK/f'{family}.ir').write_text(ir)
            (WORK/f'{family}.order').write_text(' '.join(map(str,order))+'\n')
            print('BEST',info,cost,releases,flush=True)
    print('DONE',len(seen),counts,flush=True)

if __name__ == '__main__':
    scan(sys.argv[1])

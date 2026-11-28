"""Jointly interleave per-output paths seen on independently found plateaus."""
from collections import Counter, defaultdict
from fractions import Fraction
import random

from panel import WORK, Panel, ea

names = ['control.ir','broad.ir','pilot.ir','walk.ir']
programs = [ea.parse_ir_to_ssa((WORK/f).read_text())[0] for f in names]
panels = [Panel(pg,range(16)) for pg in programs]
base = panels[0]
options = defaultdict(set)
for p in panels:
    seen = Counter()
    total = Counter(p.slots)
    routes = defaultdict(list)
    for gap,(c,a,b) in zip(p.slots,p.original):
        seen[gap] += 1
        routes[c].append((gap,Fraction(seen[gap],total[gap]+1),c,a,b))
    for c,route in routes.items():
        options[c].add(tuple(route))
varied = [c for c in options if len(options[c])>1]
hot = [c for c in varied if len({tuple((g,a,b) for g,_,_,a,b in route)
                               for route in options[c]})>1]
print('varying trees or timing',hot, 'variants',{c:len(options[c]) for c in hot},flush=True)
rng = random.Random(395)
pool = set()
for p in panels:
    pool.add((tuple(p.slots),tuple(p.original)))
best = (666,10**9)
counts = Counter()
for trial in range(300):
    anchor = rng.choice(panels)
    baseline = defaultdict(list)
    seen = Counter()
    total = Counter(anchor.slots)
    for g,(c,a,b) in zip(anchor.slots,anchor.original):
        seen[g] += 1
        baseline[c].append((g,Fraction(seen[g],total[g]+1),c,a,b))
    for c in rng.sample(hot,rng.randrange(1,len(hot)+1)):
        baseline[c] = rng.choice(sorted(options[c]))
    events = sorted((g,r+rng.choice((-1,0,0,0,1))/10000,c,a,b)
                    for route in baseline.values() for g,r,c,a,b in route)
    slots = tuple(g for g,_,_,_,_ in events)
    path = tuple((c,a,b) for _,_,c,a,b in events)
    if (slots,path) in pool:
        continue
    pool.add((slots,path))
    pg = base.build(slots,path)
    tier,cost,exact = ea.solve_tier_exact(pg,max_tier=8,cutoff=666,time_limit=.8)
    counts[cost,exact] += 1
    if not tier:
        continue
    _,birth,death,_,_,_ = ea.extract_liveness_and_cliques(pg)
    area = sum(b-a for a,b in zip(birth,death))
    if not any(c==0 and a.bit_count()==b.bit_count()==2 for c,a,b in path):
        continue
    if (cost,area)<best:
        best = cost,area
        ir = ea.emit_ir_from_ssa(pg,tier)
        assert ea.verify_and_score_ir(ir)==cost
        (WORK/'combined.ir').write_text(ir)
        print('best',trial,best, 'exact',exact, 'slots',slots,'path',path,flush=True)
print('counts',dict(counts),flush=True)

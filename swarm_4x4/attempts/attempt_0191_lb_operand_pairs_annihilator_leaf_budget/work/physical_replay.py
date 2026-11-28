"""Test the actual annihilator inequality with independently scored integral matmul programs."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
import random
import runpy

with redirect_stdout(StringIO()):
    earlier = runpy.run_path(str(next(Path(__file__).resolve().parents[2].glob('attempt_0187*/work/replay.py'))))
generate, score = earlier['generate'], earlier['score_4x4']
dot, inverse_pair, inv = earlier['dot'], earlier['inverse_pair'], earlier['inv']
counts, samples = Counter(), {}
rng = random.Random(191)
for _ in range(800):
    splits={}
    for i,j,k in rng.sample([(i,j,k) for i in range(4) for j in range(4) for k in range(4)], rng.randrange(1,8)):
        splits[i,j,k]=rng.choice([w for w in range(16) if w!=4*i+k])
    ir,rows=generate(splits)
    assert score(ir)>0
    active={f:Counter(x for u,v,t in rows if dot(f,t) for x in (u,v)) for f in range(1,16)}
    h=[f for f in active if len(active[f])>=34]
    if len(h) not in (2,3,4):continue
    near=[f for f in active if len(active[f])==33]
    occ=Counter(x for u,v,t in rows for x in (u,v))
    leaves=[(x,y,t) for u,v,t in rows for x,y in ((u,v),(v,u)) if occ[x]==1]
    n=sum(d>=2 for d in occ.values())
    F=sum(dot(f,t) and not inverse_pair(x,y,f) for x,y,t in leaves for f in near)
    good=[t for t in range(1,16) if any(all(not dot(f,t) or dot(l,inv[f]) for f in active if f not in h) for l in range(16))]
    a=[f for f in active if all(not dot(f,t) for t in good)]
    if len(h)==2:
        if len(a)==15:a=list(range(1,8))
        assert len(a)==7 and all(sum(dot(f,t) for f in a)<=4 for t in range(16))
    if len(h)==3: assert a
    if a:
        hits=max(sum(dot(f,t) for f in a) for t in range(1,16))
        assert 32*len(a)<=n*len(a)+hits*F
        for f in a:
            visible_bad=sum(bool(dot(f,t)) and t not in good for x,y,t in leaves)
            assert 32<=n+visible_bad
    key=f'H{len(h)}'
    counts[key]+=1
    samples.setdefault(key,dict(high=h,near=near,nonleaves=n,failures=F,annihilators=a))
print(json.dumps(dict(valid_programs=800,relevant_programs=counts,representative=samples),indent=2))

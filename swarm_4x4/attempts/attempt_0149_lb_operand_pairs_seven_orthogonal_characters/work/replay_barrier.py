"""Replay a fixed pair of saved certificates with only Python's integer arithmetic."""
from pathlib import Path
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor
import json,ast

root=Path(__file__).resolve().parent
hist=json.loads((root/'threshold_barrier.json').read_text())
graph=json.loads((root/'matched_barrier.json').read_text())
vs=[(int(t),) for t,n in hist['leaf'].items() for _ in range(n)]
vs += [ast.literal_eval(k) for k,n in hist['joint'].items() for _ in range(n)]
edges=graph['edges']
assert len(vs)==50 and len(edges)==36 and sum(len(v) for v in vs)==72
attached=[[] for _ in vs]
for tag,i,j in edges:
    assert i!=j
    attached[i].append(tag);attached[j].append(tag)
assert all(sorted(a)==sorted(b) for a,b in zip(attached,vs))
I=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
bit=lambda a,b:(a&b).bit_count()%2
eligible={}
T=range(1,16)
for f in T:
    active=[v for v,ts in enumerate(vs) if any(bit(f,t) for t in ts)]
    rows=[0]*len(vs)
    for t,i,j in edges:
        if bit(f,t):rows[i]^=1<<j;rows[j]^=1<<i
    piv={}
    for i in active:
        z=rows[i]
        while z:
            j=z.bit_length()-1
            if j not in piv:piv[j]=z;break
            z^=piv[j]
    assert len(piv)==32 and len(active)==hist['active'][str(f)]
    free=sorted(set(active)-piv.keys())
    assert len(free)<=1
    mask=0
    if free:
        mask=1<<free[0]
        for j in sorted(piv):
            if (piv[j]&mask).bit_count()%2:mask|=1<<j
        assert all(not ((x&mask).bit_count()%2) for x in rows)
    eligible[f]=[i for i in active if len(vs[i])==1 and mask>>i&1]
    assert len(eligible[f])<=2
for i,tags in enumerate(vs):
    if len(tags)>1:continue
    t=tags[0]
    for lo in combinations([f for f in T if bit(f,t)],3):
        if reduce(xor,[I[x] for x in lo])==0:
            assert any(hist['active'][str(f)]==33 for f in lo)
out={'P':len(edges),'D':len(vs),'vertex_counts':dict(Counter(map(len,vs))),
     'active_sum':sum(hist['active'].values()),'adjacency_rank_every_character':32,
     'potential_leaf_pairing_exceptions_per_char':eligible,
     'total_potential_leaf_pairing_exceptions':sum(map(len,eligible.values())),
     'necessary_failures_from_leaf_transversal':2*sum(len(x)==1 for x in vs)}
(root/'barrier_verification.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)

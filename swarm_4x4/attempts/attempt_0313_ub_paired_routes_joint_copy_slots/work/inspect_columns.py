from collections import Counter
import numpy as np

from budget_master import enumerate_routes
from search_scipy import Model, W, bits, tier
from semantic_scout import Trace, shape

p=W/'probe_seed.ir'
old=next(W.parent.parent.glob('attempt_0255*/work'))
m=Model(p,shape(p))
b,ready,trunc=enumerate_routes(m,np.load(old/'tie_pairs_000_dual.npy'),3,665,3500)
t=Trace(p)
arithmetic=[0]
for e in m.events:
    arithmetic.append(arithmetic[-1]+(e is not None))
for r in (29,30):
    uses=[k for k in range(m.cuts) if m.reads[r,k]]
    signatures=Counter()
    for root,path in m.columns:
        if root!=r or max(k.bit_count() for k in path)<2:
            continue
        copies=tuple((k,arithmetic[k],tier(new),tier(before)) for k,(before,after) in enumerate(zip(path,path[1:])) if (new:=after&~before))
        sources=tuple(tier(path[u]) for u in uses)
        signatures[copies,sources]+=1
    print(r, len(signatures), 'arithmetic uses', [arithmetic[k] for k in uses])
    for sig,count in sorted(signatures.items()):
        print(sig,count)

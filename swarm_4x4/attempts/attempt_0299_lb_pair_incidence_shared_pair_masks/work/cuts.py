from probe import *
import numpy as np
qs=np.arange(0,65536,2)
pc=np.array([i.bit_count() for i in range(65536)],dtype=np.int16)
leaf=pc[qs[:,None] & np.array(seen)]
pair=np.array([a|b for a in seen for b in seen])
paircap=pc[qs[:,None] & np.unique(pair)].max(axis=1)
size=pc[qs]
maxleaf=leaf.max(axis=1)
base=31*size-17*paircap
patterns={}
for h in masks:
    eligible=compatible[h]
    cap=leaf[:,eligible].max(axis=1)
    deficit=base+2*pc[qs&h]-30*cap-4*maxleaf
    hits=np.flatnonzero(deficit>0)
    patterns[h]=hits
print("binary cut solved",sum(bool(len(v)) for v in patterns.values()),flush=True)
keep=set(masks)
cuts=[]
while keep:
    weights=np.zeros(len(qs),dtype=np.int16)
    for h in keep: weights[patterns[h]]+=1
    i=int(weights.argmax())
    if weights[i]==0: break
    old=keep
    keep={h for h in old if i not in patterns[h]}
    cuts.append(int(qs[i]))
print('cuts',len(cuts),cuts,'remaining',len(keep),sorted(keep)[:20])
(w/'binary.json').write_text(json.dumps(dict(cuts=cuts,remaining=sorted(keep))))

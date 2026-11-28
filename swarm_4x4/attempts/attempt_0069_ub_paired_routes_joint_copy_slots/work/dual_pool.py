"""Cross-price the tail window with duals learned from its exact master solves."""
import ctypes
import json
import sys
import time
import numpy as np
import search as s

lib=ctypes.CDLL(str(s.W/"libwindow.so"))
lib.subset.argtypes=[s.ptr(t) for t in (np.float64,np.int32,np.int32,np.int32,np.int32,np.float64)]
lib.subset.restype=None
rows=json.loads((s.W/"window103.json").read_text())
d=list(sorted(s.W.glob('dual_503*.npy')))
count=int(sys.argv[1])
chosen=d[:count]
price=[np.load(p) for p in chosen]
print("price pool", [p.name for p in chosen],flush=True)
start=time.monotonic()
b0,e0,r0=s.model(s.BASE)
base=[s.priced(p,b0,e0,r0)[0] for p in price]
charges=[p@s.CAP for p in price]
remaining=[]
excluded=0
for rank,q in rows:
    b,e,r=s.model(q)
    active=np.ascontiguousarray((b!=b0)|(e!=e0)|np.any(r!=r0,axis=1),dtype=np.int32)
    upper=-1
    for p,v0,charge in zip(price,base,charges):
        v=v0.copy()
        lib.subset(p,b,e,r,active,v)
        upper=max(upper,float(v.sum()-charge))
        if upper>664.00001:
            excluded+=1
            break
    else:
        remaining.append((rank,upper,q))
(s.W/"dual_pool.json").write_text(json.dumps(remaining))
print("cross-priced",len(rows),"excluded",excluded,"remaining",len(remaining),
      "seconds",round(time.monotonic()-start,2),flush=True)
for i,(rank,lb,order) in enumerate(remaining[:10]):
    print("pool attempt",i,rank,lb,flush=True)
    s.search(order,60000+i,95)

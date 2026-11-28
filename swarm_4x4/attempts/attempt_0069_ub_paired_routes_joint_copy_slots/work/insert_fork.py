"""Try short-lived cheap replicas with later consumers routed to a parking copy."""
from collections import defaultdict
from itertools import combinations
import ctypes
import heapq
import sys
import time

import numpy as np
import search as s

lib=ctypes.CDLL(str(s.W/"libinterval.so"))
lib.bound_intervals.argtypes=[s.ptr(np.int32),ctypes.c_int,s.ptr(np.int64)]
lib.bound_intervals.restype=ctypes.c_int64
prefix=np.vstack([np.zeros((1,s.T),np.int64),
                  np.cumsum(np.rint(s.p0.reshape(s.K,s.T)*1e6).astype(np.int64),axis=0)])
charge=round(s.p0@s.CAP*1e6)
short=[]
seen=set()
counter=0
start=time.monotonic()
paths=[s.W/"frozen.ir",*sorted(s.W.glob("realized_103_*"))[::4]]
if len(sys.argv)>1:
    paths=paths[:int(sys.argv[1])]
if len(sys.argv)>2:
    paths=[s.W/sys.argv[2]]
prefix_name="second_fork" if len(sys.argv)>2 else "insertion"
for j,path in enumerate(paths):
    pg, addr=s.ea.parse_ir_to_ssa(path.read_text())
    uses=defaultdict(list)
    for i,op in enumerate(pg.ops):
        for src in op.srcs:
            uses[src].append(i)
    for src,leaves in sorted(uses.items()):
        if len(leaves)<2 or addr[src]>16 or src in pg.outputs:
            continue
        for n in range(1,len(leaves)):
            for redirects in combinations(leaves,n):
                retained=[u for u in leaves if u not in redirects]
                first=min(redirects)
                # Demand a post-fork read on each lifetime.
                for pos in range(max(0,src-31,min(first,max(retained))-4),min(first,max(retained))+1):
                    fresh=32+len(pg.ops)
                    ops=[]
                    for i,op in enumerate(pg.ops):
                        if i==pos:
                            ops.append(s.ea.SSAOp("copy",fresh,(src,)))
                        if i in redirects:
                            op=s.ea.SSAOp(op.code,op.dest,tuple(fresh if v==src else v for v in op.srcs))
                        ops.append(op)
                    p=s.ea.canonicalize_ssa(s.ea.SSAProgram(ops,pg.outputs))
                    key=(tuple(p.ops),p.outputs)
                    if key in seen:
                        continue
                    seen.add(key)
                    nvals,b,end,w,*_=s.ea.extract_liveness_and_cliques(p)
                    cuts=[0]
                    for i,o in enumerate(p.ops):
                        if o.code!="copy":
                            cuts.extend((i,i+1))
                    cuts.append(len(p.ops))
                    spans=np.column_stack((np.searchsorted(cuts,b),np.searchsorted(cuts,end),w)).astype(np.int32)
                    cost=lib.bound_intervals(spans,nvals,prefix)-charge
                    counter+=1
                    entry=(-cost,counter,j,src,pos,redirects,p)
                    if len(short)<170:
                        heapq.heappush(short,entry)
                    elif entry>short[0]:
                        heapq.heapreplace(short,entry)
print("insertion quick screens",len(seen),"best bound",-max(short)[0]/1e6,
      "seconds",round(time.monotonic()-start,2),flush=True)
for rank,(cost,_,j,src,pos,use,p) in enumerate(sorted(short,reverse=True)):
    ass,v,opt=s.ea.solve_tier_exact(p,max_tier=8,time_limit=1)
    print("insertion allocation",rank,-cost/1e6,j,src,pos,use,v,opt,bool(ass),flush=True)
    if ass and v<=666:
        ir=s.ea.emit_ir_from_ssa(p,ass)
        assert s.ea.verify_and_score_ir(ir)==v
        (s.W/f"{prefix_name}_{rank}.ir").write_text(ir)
        if v<665:
            break

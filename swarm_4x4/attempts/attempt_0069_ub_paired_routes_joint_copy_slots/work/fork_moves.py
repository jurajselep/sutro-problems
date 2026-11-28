"""Explicitly retime a copy and redirect a proper subset of reads across its replicas."""
from collections import defaultdict
from itertools import combinations
import ctypes
import json
import sys
import time
import numpy as np
import search as s

lib=ctypes.CDLL(str(s.W/"libinterval.so"))
lib.bound_intervals.argtypes=[s.ptr(np.int32),ctypes.c_int,s.ptr(np.int64)]
lib.bound_intervals.restype=ctypes.c_int64
pref=np.vstack([np.zeros((1,s.T),np.int64),np.cumsum(np.rint(s.p0.reshape(s.K,s.T)*1e6).astype(np.int64),axis=0)])
charge=round(s.p0@s.CAP*1e6)
start=time.monotonic()
seen=set()
short=[]
mode,lo,num=sys.argv[1:4]
lo,num=int(lo),int(num)
rows=json.loads((s.W/f"window{lo}.json").read_text())
if mode=="scan":
    for row,(_,order) in enumerate(rows[:num]):
        b,e,_=s.model(order)
        selected=[(r,s.transfer(s.previous[r][0],int(b[r]),int(e[r]),int(s.B0[r])),int(b[r])) for r in range(s.N)]
        pg=s.realize(order,selected,0)
        uses=defaultdict(list)
        for i,op in enumerate(pg.ops):
            for src in op.srcs:
                uses[src].append(i)
        for i,op in enumerate(pg.ops):
            if op.code!="copy":
                continue
            src,dst=op.srcs[0],op.dest
            # Limit the local exchange to a copy with later arithmetic consumers.
            leaves=uses[dst]
            if not leaves or dst in pg.outputs:
                continue
            pairs=[j for j in leaves if pg.ops[j].code!="copy"]
            if not pairs:
                continue
            for count in range(1,len(pairs)+1):
                for redirect in combinations(pairs,count):
                    kept=[j for j in leaves if j not in redirect]
                    if not kept:
                        continue
                    for pos in range(max(src-31,i-6,0),min(min(kept),i+7)+1):
                        if pos==i or max(redirect)<=pos:
                            continue
                        if max(kept)<=pos:
                            continue
                        seq=[]
                        for j,cur in enumerate(pg.ops):
                            if j==pos:
                                seq.append(op)
                            if j!=i:
                                seq.append(s.ea.SSAOp(cur.code,cur.dest,tuple(src if a==dst else a for a in cur.srcs))
                                           if j in redirect else cur)
                        alt=s.ea.canonicalize_ssa(s.ea.SSAProgram(seq,pg.outputs))
                        sig=(tuple(alt.ops),alt.outputs)
                        if sig in seen:
                            continue
                        seen.add(sig)
                        n,birth,end,weight,*_=s.ea.extract_liveness_and_cliques(alt)
                        cuts=[0]
                        for j,c in enumerate(alt.ops):
                            if c.code!="copy":
                                cuts.extend([j,j+1])
                        cuts.append(len(alt.ops))
                        iv=np.column_stack((
                            np.searchsorted(cuts,birth),np.searchsorted(cuts,end),weight
                        )).astype(np.int32)
                        lb=lib.bound_intervals(iv,n,pref)-charge
                        short.append((lb,row,i,pos,redirect,[(o.code,o.dest,o.srcs) for o in alt.ops],alt.outputs))
    short.sort()
    print("explicit native fork screens",len(short),"at most 664",sum(x[0]<=664e6 for x in short),
          "min bound",short[0][0]/1e6 if short else None,"seconds",round(time.monotonic()-start,2),flush=True)
    (s.W/f"moves{lo}.json").write_text(json.dumps(short[:200]))
else:
    for a,(l,row,i,pos,redirect,ops,outs) in enumerate(json.loads((s.W/f"moves{lo}.json").read_text())[:num]):
        pg=s.ea.SSAProgram([s.ea.SSAOp(c,d,tuple(u)) for c,d,u in ops],tuple(outs))
        sol,cost,exact=s.ea.solve_tier_exact(pg,max_tier=8,time_limit=1.5)
        print("move allocation",a,l/1e6,row,i,pos,redirect,cost,exact,bool(sol),flush=True)
        if sol and cost<=666:
            ir=s.ea.emit_ir_from_ssa(pg,sol)
            assert s.ea.verify_and_score_ir(ir)==cost
            (s.W/f"forkmove_{lo}_{a}.ir").write_text(ir)
            if cost<665:
                break

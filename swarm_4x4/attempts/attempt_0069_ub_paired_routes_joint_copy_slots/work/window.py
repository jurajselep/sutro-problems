"""Enumerate terminal-window topological orders using incremental native pricing."""
import ctypes
import json
import sys
import time
import numpy as np
import search as s

mode=sys.argv[1]
if mode=="scan":
    lib=ctypes.CDLL(str(s.W/"libwindow.so"))
    lib.subset.argtypes=[s.ptr(t) for t in (np.float64,np.int32,np.int32,np.int32,np.int32,np.float64)]
    lib.subset.restype=None
    lo,hi=map(int,sys.argv[2:4])
    b0,e0,r0=s.model(s.BASE)
    v0,_=s.priced(s.p0,b0,e0,r0)
    costs0=np.zeros(s.N,np.int32)
    paths0=[]
    occ0=np.zeros(s.K*s.T,np.int16)
    for r in range(s.N):
        c,rr=s.col(s.previous[r][0],int(b0[r]),r0[r])
        costs0[r]=c
        paths0.append(rr)
        occ0[rr]+=1
    assert costs0.sum()==665 and np.all(occ0<=s.CAP)
    ordered=[]
    excluded=0
    count=0
    affected=np.zeros(s.N,np.int32)
    start=time.monotonic()
    def orders(used,rest):
        if not rest:
            yield used
            return
        pending={32+i for i in rest}
        for i in rest:
            if not pending.intersection(s.basis[i][1]):
                yield from orders((*used,i),tuple(j for j in rest if j!=i))
    for suffix in orders((),s.BASE[lo:hi]):
        q=(*s.BASE[:lo],*suffix,*s.BASE[hi:])
        if q==s.BASE:
            continue
        count+=1
        b,e,rd=s.model(q)
        affected[:]=(b!=b0)|(e!=e0)|np.any(rd!=r0,axis=1)
        v=v0.copy()
        lib.subset(s.p0,b,e,rd,affected,v)
        lb=float(v.sum()-s.p0@s.CAP)
        if lb>664:
            excluded+=1
            continue
        occ=occ0.copy()
        cost=int(costs0.sum())
        for r in np.flatnonzero(affected):
            c,rr=s.col(s.transfer(s.previous[r][0],int(b[r]),int(e[r]),int(b0[r])),int(b[r]),rd[r])
            cost+=c-costs0[r]
            occ[paths0[r]]-=1
            occ[rr]+=1
        over=np.maximum(occ-s.CAP,0)
        dis=sum(abs(i-j) for i,j in enumerate(q))
        rank=(float(cost+.12*over.sum()+.28*over.max()),int(dis),lb)
        ordered.append((rank,q))
    ordered.sort()
    (s.W/f"window{lo}.json").write_text(json.dumps(ordered))
    print("window compiled screens",lo,hi,count,"excluded",excluded,"retained",len(ordered),
          "best",[(x,y[lo:hi]) for x,y in ordered[:10]],"seconds",round(time.monotonic()-start,2),flush=True)
else:
    lo,start,stop=map(int,sys.argv[2:5])
    rows=json.loads((s.W/f"window{lo}.json").read_text())
    for i,(rank,q) in enumerate(rows[start:stop],start):
        print("window attempt",lo,i,rank,flush=True)
        s.search(q,40000+lo*100+i,95)

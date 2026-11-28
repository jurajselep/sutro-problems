"""Reprice the surviving adjacent orders and ranked compound orders."""
import json
import sys
import numpy as np
import search as s

mode=sys.argv[1]
if mode=="adjacent":
    indices=[105,106,108,102,84,51,36,31,29,11,10]
    for i in indices:
        q=list(s.BASE)
        q[i:i+2]=reversed(q[i:i+2])
        s.search(q,20000+i,70,665)
elif mode=="rank":
    rows=json.loads((s.W/"shortlist.json").read_text())
    ranked=[]
    active=[p[0] for p in s.previous]
    for idx,(dual,fork,q) in enumerate(rows):
        if dual>664:
            continue
        b,e,reads=s.model(q)
        delta=np.zeros(s.K*s.T,dtype=int)
        total=0
        for r in range(s.N):
            c,rr=s.col(s.transfer(active[r],int(b[r]),int(e[r]),int(s.B0[r])),int(b[r]),reads[r])
            total+=c
            delta[rr]+=1
        over=np.maximum(delta-s.CAP,0)
        # Cost plus the integral of overloads under a small penalty, then locality.
        changed=sum(i!=j for i,j in enumerate(q))
        rank=(total+.14*over.sum()+.3*over.max(),changed,dual)
        ranked.append((rank,idx,q))
    ranked.sort()
    (s.W/"focus_rank.json").write_text(json.dumps(ranked))
    for rank,i,q in ranked[:75]:
        if q==list(s.BASE):
            continue
        print("attempt",i,rank,flush=True)
        s.search(q,i,55)

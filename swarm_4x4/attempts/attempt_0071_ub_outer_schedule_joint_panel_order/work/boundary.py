"""Overlap two adjacent B-column stages and interleave their late reductions."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys
import numpy as np
from dual import ea,solve
from local import order_ops

W=Path(__file__).resolve().parent

def run(path,seed,limit):
    pg,_=ea.parse_ir_to_ssa(path.read_text())
    sem=ea.decompile_semantics(pg)
    N=len(pg.ops)
    _,pref,_=solve(pg,range(N))
    prods={sem[o.dest][1]:o.dest for o in pg.ops if o.code=='mul' and sem[o.dest][2]==8}
    bcopy={sem[o.dest][2]:o.dest for o in pg.ops if o.code=='copy' and sem[o.dest][:2]==('B',3)}
    copy_order=sorted(bcopy,key=bcopy.get)
    adds={c:[o.dest for o in pg.ops if o.code=='add' and sem[o.dest][1]==c] for c in prods}
    roots={i:i for i in range(32)}
    for o in pg.ops:
        if o.code=='copy':roots[o.dest]=roots[o.srcs[0]]
    rng=random.Random(seed)
    seen=set()
    picks=[]
    for prev,nxt in zip(copy_order,copy_order[1:]):
      boundary=bcopy[nxt]
      for r,s in product(range(4),repeat=2):
        cx,cy=4*r+prev,4*s+nxt
        x,y=prods[cx],prods[cy]
        if abs(x-boundary)>20 or abs(y-boundary)>20:continue
        for mode,dx,dy,retime in product(range(7),[-4,-2,1,3],[-5,-3,-1,2],range(3)):
            ops=list(pg.ops)
            p={v:v*64 for v in range(32+N)}
            p[x]=64*(boundary+dx)
            p[y]=64*(boundary+dy)+4
            # Either keep both staged values, or bypass the stage for one crossing read.
            if mode>=3:
                z=x if mode in (3,5) else y
                copy=bcopy[prev if z==x else nxt]
                o=ops[z-32]
                src=tuple(roots[v] if v==copy else v for v in o.srcs)
                if src==o.srcs:continue
                ops[z-32]=ea.SSAOp('mul',z,src)
            if mode in (1,2,5,6):
                c=cx if mode in (1,5) else cy
                inner,outer=adds[c][-2:]
                a,b=ops[outer-32].srcs
                if b==inner:a,b=b,a
                if a==inner:
                    u,v=ops[inner-32].srcs
                    if v==prods[c]:u,v=v,u
                    ops[inner-32]=ea.SSAOp('add',inner,(u,b))
                    ops[outer-32]=ea.SSAOp('add',outer,(inner,v))
            for c,z in [(cx,x),(cy,y)]:
                for i,v in enumerate(adds[c]):
                    if retime==2 or v>=z-2:
                        p[v]=max(p[s] for s in ops[v-32].srcs)+i+1+(64 if retime==1 else 0)
            if mode!=0:
                for c in [prev,nxt]:
                    v=bcopy[c]
                    uses=[o.dest for o in ops if v in o.srcs]
                    if uses and min(p[u] for u in uses)<p[v]:
                        p[v]=min(p[u] for u in uses)-1-64*(retime==1)
            else:
                # Route-preserving mode must shift both actual stage positions.
                p[bcopy[prev]]=min(p[bcopy[prev]],p[x]-2)
                p[bcopy[nxt]]=min(p[bcopy[nxt]],p[y]-2)
            q=ea.canonicalize_ssa(ea.SSAProgram(order_ops(ops,p,pg.outputs),pg.outputs))
            key=tuple((o.code,*sorted(o.srcs)) for o in q.ops),q.outputs
            if key in seen:continue
            seen.add(key)
            _,b,e,w,_,_=ea.extract_liveness_and_cliques(q)
            b=np.minimum(b,len(pref)-1);e=np.minimum(e,len(pref)-1)
            lb=(np.min(np.asarray(w)[:,None]*np.arange(1,9)*256+pref[e]-pref[b],axis=1).sum()-np.arange(1,14,2)@pref[-1,:7])/256
            picks.append((-lb,rng.random(),mode,q,(prev,nxt,r,s,dx,dy,retime)))
    print('generated',len(seen),flush=True)
    counts=Counter()
    best=1000
    for i,(_,_,mode,q,params) in enumerate(sorted(picks)[:limit],1):
        a,m,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=668,time_limit=.3)
        counts[m]+=1
        if a and m<best:
            ir=ea.emit_ir_from_ssa(q,a)
            assert ea.verify_and_score_ir(ir)==m
            best=m
            (W/f'boundary{seed}.ir').write_text(ir)
            print('BEST',m,exact,mode,params,flush=True)
            if m<665:break
        if i%200==0:print('progress',i,best,min(counts),flush=True)
    print('FINAL',i,best,dict(counts),flush=True)

if __name__=='__main__':
    run(Path(sys.argv[1]),*map(int,sys.argv[2:]))

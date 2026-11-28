"""Pair two early reductions and move their products to the preceding stage boundary."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys
import warnings

import numpy as np
from dual import ea, solve
from local_lib import order_ops

W=Path(__file__).resolve().parent
def run(path, seed, per_pair):
    warnings.filterwarnings('ignore',message='Unrecognized options')
    pg, _=ea.parse_ir_to_ssa(Path(path).read_text())
    sem=ea.decompile_semantics(pg)
    n=len(pg.ops)
    _,price,_=solve(pg,range(n))
    rows=np.diff(price,axis=0)
    cap=np.arange(1,14,2)
    tiers=np.arange(1,9)*256
    ops=pg.ops
    terms=[{} for c in range(16)]
    adds=[[] for c in range(16)]
    for o in ops:
        if o.code=='mul':
            terms[sem[o.dest][1]][sem[o.dest][2]]=o.dest
        if o.code=='add':
            adds[sem[o.dest][1]].append(o.dest)
    Bstage={o.dest: [u.dest for u in ops if u.code=='mul' and o.dest in u.srcs]
            for o in ops if o.code=='copy' and sem[o.dest][0]=='B'}
    _,birth,end,_,_,_=ea.extract_liveness_and_cliques(pg)
    pairs=[(c,d) for c,d in combinations(range(16),2) if
           sum(max(0,min(end[x],end[y])-max(birth[x],birth[y]))
               for x,y in product(terms[c].values(),terms[d].values()))>=40]
    rng=np.random.default_rng(seed)
    screen=[]
    seen=set()
    choices=[(0,4),(1,4),(2,4),(3,4),(4,4),(5,2),(6,4)]
    edges=((1,2),(1,4),(2,4))
    for c,d in pairs:
        a,b=terms[c],terms[d]
        short=[]
        for left,right in product(edges,repeat=2):
          for move,opt in product(choices,range(4)):
            def at(u): return 48*u
            pr={i:at(i) for i in range(32+n)}
            new=list(ops)
            touched=[]
            for side,(cell,pair) in enumerate(((c,left),(d,right))):
                z=terms[cell][move[1]]
                touched.append(z)
                arr=next((v for v in Bstage.values() if z in v),[z])
                lo,hi=min(arr),max(arr)
                which=(move[0]+2*side)%7
                if which==0: pr[z]=at(lo)-4
                if which==1: pr[z]=at(hi)+4
                if which==2: pr[z]=at(z)+48
                if which==3: pr[z]=at(z)-48
                if which==4: pr[z]=at(z)+20
                if which==5: pr[z]=at(z)-20
                if which==6: pr[z]=at(z)+96
                w,u,v=adds[cell]
                t=terms[cell]
                unused=next(k for k in (1,2,4) if k not in pair)
                operands=([t[pair[0]],t[pair[1]]],
                          [w,t[8] if opt&1 else t[unused]],
                          [u,t[unused] if opt&1 else t[8]])
                for i,(dest,srcs) in enumerate(zip((w,u,v),operands)):
                    new[dest-32]=ea.SSAOp('add',dest,tuple(srcs))
                    pr[dest]=max(pr[s] for s in srcs)+1
                    if i==0 and opt&2:
                        last=max((max(uses) for uses in Bstage.values()
                                  if uses and any(s in uses for s in srcs)), default=0)
                        pr[dest]=max(pr[dest],at(last)+11+side)
            ordered=order_ops(new,pr,pg.outputs)
            ids=[o.dest for o in ordered]
            new_mul_order=[o.dest for o in ordered if o.code=='mul']
            old_mul_order=[o.dest for o in ops if o.code=='mul']
            if new_mul_order==old_mul_order:continue
            q=ea.canonicalize_ssa(ea.SSAProgram(ordered,pg.outputs))
            key=tuple(tuple(sorted(o.srcs)) for o in q.ops),q.outputs
            if key in seen:continue
            seen.add(key)
            _,be,en,w,_,_=ea.extract_liveness_and_cliques(q)
            rr=rows[np.array([0]+[v-31 for v in ids])]
            pref=np.vstack([np.zeros(8,dtype=np.int64),np.cumsum(rr,axis=0)])
            lb=(np.min(np.asarray(w)[:,None]*tiers+pref[en]-pref[be],axis=1).sum()-cap@pref[-1,:7])
            if lb>665*256:continue
            short.append((-lb,rng.random(),q,(c,d,left,right,move,opt)))
        screen.extend(sorted(short)[:per_pair])
    print('SCREENED',len(seen),'pairs',len(pairs),'shortlist',len(screen),flush=True)
    counts=Counter()
    best=1000
    for index,(_,_,q,record) in enumerate(sorted(screen),1):
        assign,cost,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=667,time_limit=.4)
        counts[cost]+=1
        if assign and cost<best:
            best=cost
            ir=ea.emit_ir_from_ssa(q,assign)
            assert ea.verify_and_score_ir(ir)==cost
            (W/f'early{seed}.ir').write_text(ir)
            print('BEST',best,index,record,exact,flush=True)
            if best<665:break
        if index%250==0:print('PROGRESS',index,'min',min(counts),'ties',counts[665],flush=True)
    print('FINAL',sum(counts.values()),dict(counts),'witness',best,flush=True)
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))

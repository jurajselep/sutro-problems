"""Move the cheap first use between two A-row forks during reordered finalization."""
from pathlib import Path
from collections import Counter
from itertools import product,combinations
import random
import sys
from local import order_ops
from dual import ea,solve
import numpy as np
W=Path(__file__).resolve().parent

def run(paths,limit):
    rng=random.Random(7108)
    counts=Counter()
    best=1000
    for path in paths:
        pg,_=ea.parse_ir_to_ssa(path.read_text())
        sem=ea.decompile_semantics(pg)
        n=len(pg.ops)
        _,pref,_=solve(pg,range(n))
        copies={}
        for o in pg.ops:
            if o.code=='copy' and sem[o.dest][0]=='A' and sem[o.dest][2]==3:
                copies.setdefault(sem[o.dest][1],[]).append(o.dest)
        uses={r:[o.dest for o in pg.ops if o.code=='mul' and sem[o.dest][2]==8 and sem[o.dest][1]//4==r] for r in range(4)}
        variants=[]
        seen=set()
        def pack(ops,p,z):
            cell=sem[z][1]
            for i,o in enumerate(ops):
                if o.code=='add' and sem[o.dest][1]==cell and o.dest>z:
                    p[o.dest]=max(p[u] for u in o.srcs)+1
        for r,s in combinations(copies,2):
          for a,b in product(range(4),repeat=2):
            x,y=uses[r][a],uses[s][b]
            if abs(x-y)>14:continue
            for dx,dy,pattern in product((-3,-1,0,1,3),(-3,-1,0,1,3),range(4)):
                if not dx and not dy:continue
                ops=list(pg.ops)
                p={v:v*32 for v in range(32+n+2)}
                p[x]+=32*dx+1;p[y]+=32*dy-1
                pack(ops,p,x);pack(ops,p,y)
                for side,(row,z) in enumerate(((r,x),(s,y))):
                    cp=copies[row][0]
                    old=copies[row][-1]
                    new=32+len(ops)
                    split=((pattern>>side)&1)==1
                    first=min(uses[row],key=p.get)
                    p[cp]=p[first]-2
                    if split:
                        p[new]=min(p[v] for v in uses[row] if v!=first)-1
                        ops.append(ea.SSAOp('copy',new,(cp,)))
                    for v in uses[row]:
                        o=ops[v-32]
                        replacement=new if split and v!=first else cp
                        ops[v-32]=ea.SSAOp('mul',v,tuple(replacement if u in (old,cp) else u for u in o.srcs))
                q=ea.canonicalize_ssa(ea.SSAProgram(order_ops(ops,p,pg.outputs),pg.outputs))
                key=tuple((o.code,*sorted(o.srcs)) for o in q.ops),q.outputs
                if key in seen:continue
                seen.add(key)
                _,b,e,w,_,_=ea.extract_liveness_and_cliques(q)
                b=np.minimum(b,len(pref)-1);e=np.minimum(e,len(pref)-1)
                lb=(np.min(np.asarray(w)[:,None]*np.arange(1,9)*256+pref[e]-pref[b],axis=1).sum()-np.arange(1,14,2)@pref[-1,:7])/256
                variants.append((-lb,rng.random(),q))
        for _,_,q in sorted(variants)[:limit]:
            a,c,ex=ea.solve_tier_exact(q,max_tier=8,cutoff=668,time_limit=.25)
            counts[c]+=1
            if a and c<best:
                best=c
                ir=ea.emit_ir_from_ssa(q,a)
                assert ea.verify_and_score_ir(ir)==c
                (W/'delayed_fork.ir').write_text(ir)
                print('best',best,path,flush=True)
                if c<665:return
        print('done',path,'screened',len(seen),'allocated',sum(counts.values()),'min',min(counts),flush=True)
if __name__=='__main__':
    run(list(map(Path,sys.argv[2:])),int(sys.argv[1]))

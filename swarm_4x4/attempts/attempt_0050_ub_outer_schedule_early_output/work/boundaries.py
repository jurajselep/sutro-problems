"""Find distinct exact-cost tier maps of the witness with varied boundary priorities."""
from joint import W,ea,setup
import sys
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

def main(seed,cut):
    rng=np.random.default_rng(6657+cut)
    prefix,_,_,boundary=setup(cut,seed)
    pg,addr=ea.parse_ir_to_ssa(open(seed).read())
    n,birth,end,reads,cliques,_=ea.extract_liveness_and_cliques(pg)
    tiers=7
    rr=[]; cc=[]; vv=[]; lower=[]; upper=[]
    def row(col,val,lo,hi):
        rr.extend([len(lower)]*len(col)); cc.extend(col); vv.extend(val)
        lower.append(lo); upper.append(hi)
    for v in range(n):
        row([v*tiers+t for t in range(tiers)],[1]*tiers,1,1)
    for cl in cliques:
        for t in range(tiers):
            if len(cl)>2*t+1:
                row([v*tiers+t for v in cl],[1]*len(cl),-np.inf,2*t+1)
    weights=np.outer(reads,np.arange(1,tiers+1)).ravel()
    row(list(range(n*tiers)),weights,667,667)
    matrix=coo_matrix((vv,(rr,cc)),shape=(len(lower),n*tiers)).tocsc()
    constraints=LinearConstraint(matrix,lower,upper)
    live={addr[v]:v for v in range(32)}
    for op in pg.ops[:cut]: live[addr[op.dest]]=op.dest
    bvars={x:live[a] for x,a in boundary.items()}
    count=np.zeros(n)
    for op in pg.ops[:cut]:
        for s in op.srcs: count[s]+=1
    duplicate=set()
    for i in range(35):
        w=np.zeros(n)
        if i==0: w=count
        elif i==1: w=-count
        elif i==2:
            for ident,v in bvars.items():
                w[v]=2 if ident < 32 else 1
        else:
            for ident,v in bvars.items():
                w[v]=rng.choice([-2,-1,0,1,2],p=[.14,.21,.30,.21,.14])
            w+=rng.choice([-.13,0,.13])*count
        objective=np.outer(w,np.arange(1,tiers+1)).ravel()
        res=milp(objective,integrality=np.ones(n*tiers),bounds=Bounds(0,1),constraints=constraints,
                 options={'time_limit':1.1})
        if res.x is None:
            print(i,'empty',res.status,flush=True)
            continue
        ts=1+res.x.reshape((n,tiers)).argmax(axis=1)
        key=tuple(ts[v] for v in bvars.values())
        if key not in duplicate:
            duplicate.add(key)
            ir=ea.emit_ir_from_ssa(pg,ea.color_tiers_fast(n,birth,end,reads,ts))
            assert ea.verify_and_score_ir(ir)==667
            dest=W/f'alt{cut}_{i}.ir'
            dest.write_text(ir)
            _,cost,remaining,boundary=setup(cut,dest)
            (W/f'alt{cut}_{i}.cut').write_text(f'{cost} {remaining} {len(boundary)}\n'+''.join(f'{x} {ea.addr_cost(a)}\n' for x,a in boundary.items()))
            print(i,'score',667,'prefix',cost,key,flush=True)
if __name__=='__main__': main(sys.argv[1],int(sys.argv[2]))

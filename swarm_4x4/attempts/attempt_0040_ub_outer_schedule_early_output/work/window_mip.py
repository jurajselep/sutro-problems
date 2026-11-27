"""Linear-integer joint scheduling and tier allocation around output completion."""
import argparse
import json
import warnings
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix
import numpy as np
from early import ea,W

class Problem:
    def __init__(self):
        self.cost = []
        self.integer = []
        self.rows = []
        self.lower = []
        self.upper = []
    def var(self,cost=0,integer=True):
        idx=len(self.cost)
        self.cost.append(cost)
        self.integer.append(integer)
        return idx
    def row(self, coeff, lo=-np.inf, hi=np.inf):
        self.rows.append(dict(coeff))
        self.lower.append(lo)
        self.upper.append(hi)
    def solve(self, time):
        rr,cc,vv = zip(*[(i,j,k) for i,row in enumerate(self.rows) for j,k in row.items() if k])
        mat=coo_matrix((vv,(rr,cc)),shape=(len(self.rows),len(self.cost))).tocsc()
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore',message='Unrecognized options detected')
            return milp(self.cost,integrality=self.integer,bounds=Bounds(0,1),
                        constraints=LinearConstraint(mat,self.lower,self.upper),
                        options={'time_limit':time,'mip_rel_gap':0.0,'threads':1})

def solve(ir,lo,hi,goal,limit):
    pg,_=ea.parse_ir_to_ssa(ir)
    n,birth,end,reads,_,_=ea.extract_liveness_and_cliques(pg)
    readers=[[] for _ in range(n)]
    for op in pg.ops:
        for s in op.srcs:
            readers[s].append(birth[op.dest])
    for v in pg.outputs:
        readers[v].append(len(pg.ops)+1)
    p=Problem()
    ts=[[p.var(reads[v]*t) for t in range(1,8)] for v in range(n)]
    for tier in ts:
        p.row([(x,1) for x in tier],1,1)
    p.row([(j,c) for j,c in enumerate(p.cost)],hi=goal)
    places=range(lo,hi+1)
    pos={i:{j:p.var() for j in places} for i in places}
    for i in places:
        p.row([(x,1) for x in pos[i].values()],1,1)
        p.row([(pos[j][i],1) for j in places],1,1)
    early=[(x,1) for v in pg.outputs if birth[v] in pos for j,x in pos[birth[v]].items() if j<birth[v]]
    p.row(early,lo=1)
    for v in range(n):
        if birth[v] in pos:
            for reader in readers[v]:
                if reader not in pos:
                    continue
                for k in places:
                    # If the reader runs by k, its producer must run strictly before k.
                    p.row([(pos[reader][j],1) for j in places if j<=k]+
                          [(pos[birth[v]][j],-1) for j in places if j<k],hi=0)
    seen=set()
    for g in range(1,len(pg.ops)+2):
        uncertain=[]
        fixed=[]
        for v in range(n):
            b=birth[v]
            e=end[v]
            if g<=lo or g>hi:
                if b<g<=e:
                    fixed.append(v)
                continue
            if b>=g and b not in pos:
                continue
            if not any(r>=g or r in pos for r in readers[v]):
                continue
            if b not in pos and any(r>=g and r not in pos for r in readers[v]):
                fixed.append(v)
                continue
            born = [(pos[b][j],1) for j in places if j<g] if b in pos else []
            deaths = [[]] if any(r>=g and r not in pos for r in readers[v]) else [
                [(pos[r][j],1) for j in places if j>=g] for r in readers[v] if r in pos]
            uncertain.append((v,born,deaths))
        if not uncertain:
            k=tuple(fixed)
            if k in seen:
                continue
            seen.add(k)
        for t in range(7):
            cap=2*t+1
            if len(uncertain)+len(fixed)<=cap:
                continue
            occ=[(ts[v][t],1) for v in fixed]
            for v,born,deaths in uncertain:
                y=p.var(integer=False)
                for alive in deaths:
                    p.row([(ts[v][t],1),(y,-1)]+born+alive,hi=bool(born)+bool(alive))
                occ.append((y,1))
            p.row(occ,hi=cap)
    m=p.solve(limit)
    info=dict(first=lo,last=hi,goal=goal,message=m.message,status=m.status,
              bound=getattr(m,'mip_dual_bound',None),cost=m.fun, vars=len(p.cost),rows=len(p.rows))
    print(json.dumps(info),flush=True)
    if m.x is None:
        return None,None
    placement={i:next(j for j,x in pos[i].items() if m.x[x]>.5) for i in places}
    new_ops=sorted(pg.ops,key=lambda o:placement.get(birth[o.dest],birth[o.dest]))
    old_ids=list(range(32))+[o.dest for o in new_ops]
    new=ea.canonicalize_ssa(ea.SSAProgram(new_ops,pg.outputs))
    n,b,e,r,_,_=ea.extract_liveness_and_cliques(new)
    tier=[next(t for t,x in enumerate(ts[v],1) if m.x[x]>.5) for v in old_ids]
    out=ea.emit_ir_from_ssa(new,ea.color_tiers_fast(n,b,e,r,tier))
    score=ea.verify_and_score_ir(out)
    assert score==round(m.fun)
    return score,out

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--seed',default='cross_seed.ir')
    a.add_argument('--limit',type=float,default=40)
    a.add_argument('--goal',type=int,default=668)
    a.add_argument('windows',nargs='+')
    opt=a.parse_args()
    seed=(W/opt.seed).read_text()
    for window in opt.windows:
        c,ir=solve(seed,*map(int,window.split(':')),opt.goal,opt.limit)
        if ir:
            (W/f'window_mip_{c}.ir').write_text(ir)
            opt.goal=c-1

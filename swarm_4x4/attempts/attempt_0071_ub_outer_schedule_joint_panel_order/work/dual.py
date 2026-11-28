"""Exact integer dual prices for a fixed topological order, with an unbounded spill tier."""
import argparse, json, os, sys, time
from pathlib import Path
from collections import Counter
from itertools import chain
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

REPO = Path(os.environ.get('SUTRO_REPO',os.getcwd()))
sys.path.insert(0,str(next((REPO/'swarm_4x4/attempts').glob('attempt_0009*/work'))))
import exact_alloc as ea
SCALE=256

def data(pg, order):
    m=len(order); n=m+32
    b=[0]*n; e=[0]*n; w=[0]*n
    for tick,i in enumerate(order,1):
        op=pg.ops[i]
        b[op.dest]=tick
        for v in op.srcs:
            assert b[v]<tick and (v<32 or b[v])
            e[v]=tick;w[v]+=1
    for v in pg.outputs:e[v]=m+1;w[v]+=1
    assert all(a<z for a,z in zip(b,e))
    return b,e,w

def solve(pg,order,weights=None):
    b,e,w=data(pg,order); m=len(order); n=m+32; K=8
    rows=[];cols=[]
    for v,(birth,end) in enumerate(zip(b,e)):
        for g in range(birth,end):
            for t in range(K-1):
                rows.append(g*(K-1)+t);cols.append(v*K+t)
    A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=((m+1)*(K-1),n*K)).tocsc()
    eq=coo_matrix((np.ones(n*K),(np.repeat(np.arange(n),K),np.arange(n*K))),shape=(n,n*K)).tocsc()
    caps=np.tile(np.arange(1,2*(K-1),2),m+1)
    costs=(np.array(w)[:,None]*np.arange(1,K+1)).ravel()
    sol=linprog(costs,A_ub=A,b_ub=caps,A_eq=eq,b_eq=np.ones(n),bounds=(0,None),method='highs',options={'threads':1})
    assert sol.success
    prices=np.maximum(0,np.rint(-SCALE*sol.ineqlin.marginals).astype(np.int64).reshape(m+1,K-1))
    pref=np.vstack([np.zeros((1,K),dtype=np.int64),np.cumsum(np.column_stack([prices,np.zeros(m+1,dtype=np.int64)]),axis=0)])
    net=np.min(np.asarray(w)[:,None]*np.arange(1,K+1)*SCALE+pref[e]-pref[b],axis=1)
    bound=int(np.sum(net)-caps@prices.ravel())
    assert bound/SCALE<=sol.fun+1e-5
    return bound,pref,sol

def order_of(m,jobs):
    order=list(range(m))
    for i,j,k in jobs:order[i:k]=order[j:k]+order[i:j]
    return order

def save_prices(path,pref):
    with path.open('a') as f:
        for row in pref:print(' '.join(map(str,row)), file=f)

def init(pg,path):
    (path/'program').write_text(str(len(pg.ops))+'\n'+'\n'.join(' '.join(map(str,(len(o.srcs),*o.srcs))) for o in pg.ops)+'\n'+' '.join(map(str,pg.outputs))+'\n')
    bound,pref,sol=solve(pg,list(range(len(pg.ops))));(path/'prices').write_text('')
    save_prices(path/'prices',pref);print('seed LP',sol.fun,'rational bound',bound/SCALE,flush=True)

def check(pg,path,order,best=666):
    q=ea.canonicalize_ssa(ea.SSAProgram([pg.ops[i] for i in order],pg.outputs))
    assignment,cost,finished=ea.solve_tier_exact(q,cutoff=best,max_tier=8,time_limit=2)
    if assignment:
        ir=ea.emit_ir_from_ssa(q,assignment);assert ea.verify_and_score_ir(ir)==cost
        (path/f'witness_{cost}.ir').write_text(ir)
    return cost, bool(assignment), bool(finished)

def main():
    a=argparse.ArgumentParser();a.add_argument('seed',type=Path);a.add_argument('directory',type=Path);a.add_argument('cmd',choices=('init','check','price'));a.add_argument('items',nargs='*');args=a.parse_args()
    pg,_=ea.parse_ir_to_ssa(args.seed.read_text());d=args.directory;d.mkdir(exist_ok=True,parents=True)
    if args.cmd=='init':init(pg,d);return
    coords=list(map(int,args.items));jobs=[tuple(coords[i:i+3]) for i in range(0,len(coords),3)]
    order=order_of(len(pg.ops),jobs);b,pr,sol=solve(pg,order)
    print(jobs,sol.fun,b/SCALE,check(pg,d,order) if b<=665*SCALE else 'excluded')
    if args.cmd=='price': save_prices(d/'prices',pr)
if __name__=='__main__':
    main()

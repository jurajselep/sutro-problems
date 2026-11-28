"""Price paired tree/placement changes while retaining the A-copy handoff."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import random
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from packet import WORK, allocate, ea
from trees import schedules
from exchange import valid

SCALE = 10000


def price(p, comp, nT=8):
    n,birth,end,reads,*_=ea.extract_liveness_and_cliques(p)
    costs=(np.array(reads)[:,None]*np.arange(1,nT+1)).ravel()
    eq=coo_matrix((np.ones(n*nT),(np.repeat(np.arange(n),nT),np.arange(n*nT))),shape=(n,n*nT)).tocsc()
    L = len(p.ops)+1
    cheap=np.arange(1,nT+1)*2-1
    rows=[]
    cols=[]
    for v,(b,e) in enumerate(zip(birth,end)):
        for g in range(b,e):
            rows.extend(range(g*nT,(g+1)*nT))
            cols.extend(range(v*nT,(v+1)*nT))
    mat=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(L*nT,n*nT)).tocsc()
    bounds=np.broadcast_to([0.,np.inf],(n*nT,2)).copy()
    bounds[comp*nT+1:(comp+1)*nT,1]=0.
    result=linprog(costs,A_ub=mat,b_ub=np.tile(cheap,L),A_eq=eq,b_eq=np.ones(n),
                   bounds=bounds,method='highs')
    assert result.success
    rents=np.rint(np.maximum(0,-result.ineqlin.marginals)*SCALE).astype('int64').reshape(L,nT)
    fixed=(rents*cheap).sum()
    return rents,fixed,result.fun


def bound(raw,out,comp,rents,fixed,permute):
    L,nT = rents.shape
    n=L+31
    assert len(raw)+1==L
    pos=np.empty(n,dtype='int64')
    pos[:32]=0
    for i,o in enumerate(raw,1):
        pos[o.dest]=i
    rd=np.zeros(n,dtype='int64')
    end=pos.copy()
    for i,o in enumerate(raw,1):
        for s in o.srcs:
            if pos[s]>=i:
                return None
            end[s]=i
            rd[s]+=1
    for s in out:
        end[s]=L
        rd[s]+=1
    if permute:
        rents=rents[[o.dest-32 for o in raw]+[L-1],:]
    prefix=np.vstack((np.zeros((1,nT),dtype='int64'),rents.cumsum(axis=0)))
    by_t=rd[:,None]*np.arange(1,nT+1)*SCALE+prefix[end]-prefix[pos]
    best=by_t.min(axis=1)
    best[comp]=by_t[comp,0]
    return best.sum()-fixed,pos,end


def edits(p,c):
    sem=ea.decompile_semantics(p)
    removed={o.dest for o in p.ops if o.code=='add' and sem[o.dest][:2]==('C',c)}
    for raw,tree,slots in schedules(p,c):
        chosen=sorted((o for o in raw if o.dest in removed),key=lambda o:o.dest)
        base=[o for o in p.ops if o.dest not in removed]
        successor=[base[g].dest if g<len(base) else len(p.ops)+32 for g in slots]
        yield removed,tuple(zip(successor,chosen)),(c,tree,slots)


def combine(p,group):
    drops=set().union(*(removed for removed,_,_ in group))
    adds={}
    for _,ins,_ in group:
        for k,o in ins:
            # Advance to the next fixed operation if the other tree moved this anchor.
            while k in drops:
                k+=1
            adds.setdefault(k,[]).append(o)
    ops=[]
    for o in p.ops:
        ops.extend(adds.get(o.dest,()))
        if o.dest not in drops:
            ops.append(o)
    ops.extend(adds.get(32+len(p.ops),()))
    return ops


def run():
    ap=ArgumentParser()
    ap.add_argument('--seconds',type=float,default=120)
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--mode',choices=['A','B'],default='A')
    args=ap.parse_args()
    origin='pair_base.ir' if args.mode=='A' else 'pair_b_base.ir'
    p,old=ea.parse_ir_to_ssa((WORK/origin).read_text())
    donor,comp,watch,span=(124,119,(120,121),47) if args.mode=='A' else (146,151,(152,),9)
    assert old[comp]==1
    rents,fixed,obj=price(p,comp)
    costs={}
    for m in (False,True):
        print('dual check',obj,bound(p.ops,p.outputs,comp,rents,fixed,m)[0]/SCALE,flush=True)
    by_out={}
    for c in range(16):
        opts=[]
        for e in edits(p,c):
            raw=combine(p,[e])
            x=bound(raw,p.outputs,comp,rents,fixed,False)
            if x is None:
                continue
            y=bound(raw,p.outputs,comp,rents,fixed,True)
            if max(x[0],y[0])>667*SCALE:
                continue
            if raw==p.ops:
                continue
            opts.append((max(x[0],y[0]), e))
        opts.sort(key=lambda x:x[0])
        by_out[c]=opts[:50]
    print('shortlist',[(c,len(o),o[0][0]/SCALE if o else None) for c,o in by_out.items()],flush=True)
    trials=[(a+b,e,f) for c,d in combinations(range(16),2) for a,e in by_out[c] for b,f in by_out[d]]
    rng=random.Random(419)
    rng.shuffle(trials)
    trials.sort(key=lambda x:int(x[0]//(SCALE*2)))
    print('pairs',len(trials),flush=True)
    counts=Counter()
    stop=time.monotonic()+args.seconds
    best=args.cap+1
    seen=set()
    for _,e,f in trials:
        if time.monotonic()>stop:
            break
        counts['pair']+=1
        raw=combine(p,[e,f])
        x=bound(raw,p.outputs,comp,rents,fixed,False)
        if x is None:
            counts['dependency']+=1
            continue
        value,b,eend=x
        if b[donor]+span<=eend[donor] or not all(b[comp]<b[w]<=eend[comp] for w in watch):
            counts['handoff']+=1
            continue
        if value>(best-1)*SCALE or bound(raw,p.outputs,comp,rents,fixed,True)[0]>(best-1)*SCALE:
            counts['dual cutoff']+=1
            continue
        q=valid(raw,p.outputs)
        new_comp=int(b[comp])+31
        key=(tuple(q.ops),new_comp)
        if key in seen:
            continue
        seen.add(key)
        addr,cost,exact=allocate(q,eligible=(new_comp,),cutoff=best,max_tier=8,time_limit=.5)
        counts[cost if addr else ('exact-tier cutoff' if cost<10**9 else 'unknown')]+=1
        if not addr:
            continue
        best=cost
        ir=ea.emit_ir_from_ssa(q,addr)
        assert ea.verify_and_score_ir(ir)==cost and addr[new_comp]==1
        (WORK/f'paired_{args.mode}.ir').write_text(ir)
        d=dict(cost=cost,exact=exact,changes=(e[2],f[2]),donor=(int(b[donor]),int(eend[donor])),
               competitor=(int(b[comp]),int(eend[comp])),comp_id=new_comp)
        (WORK/f'paired_{args.mode}.txt').write_text(repr(d)+'\n')
        print(d,flush=True)
    print('finish',dict(counts),flush=True)

if __name__=='__main__':
    run()

"""Rank window orders by Pareto DP with a global allocator's dual prices."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
import sys

import numpy as np
from probe import ea, WORK, ROOT

sys.path.insert(0,str(next((ROOT/'swarm_4x4/attempts').glob('attempt_0079*/work'))))
import dual


def run(a):
    pg,address=ea.parse_ir_to_ssa(a.seed.read_text())
    nops=len(pg.ops)
    _, b, e, reads, _, _=ea.extract_liveness_and_cliques(pg)
    seed_bound,pref,sol=dual.solve(pg,list(range(nops)))
    prices=np.diff(pref,axis=0)
    objective=np.arange(1,9)*dual.SCALE
    seen={}
    totals=Counter()
    for m in a.widths:
        with subprocess.Popen([WORK/'relaxed_dp'],stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE,text=True) as solver:
            for left in range(a.lo,min(a.hi,nops-m+1),a.stride):
                right=left+m
                ops=pg.ops[left:right]
                users={}
                for k,op in enumerate(ops):
                    for s in op.srcs:
                        users.setdefault(s,set()).add(k)
                values={v for v in range(len(b)) if b[v]<=right and e[v]>left}
                relevant={v for v in values if not (b[v]<=left and e[v]>right)}
                constant=np.zeros(len(b),dtype=np.int64)
                rows=[]
                frozen=[0]*8
                for v in range(len(b)):
                    base=reads[v]*objective
                    if v not in relevant:
                        if v in values:
                            frozen[ea.addr_cost(address[v])-1]+=1
                        constant[v]=min(base+pref[e[v]]-pref[b[v]])
                        continue
                    if b[v]<=left:
                        base=base+pref[left+1]-pref[b[v]]
                    if e[v]>right:
                        base=base+pref[e[v]]-pref[right]
                    src=-1 if b[v]<=left else b[v]-left-1
                    uses=sorted(users.get(v,()))
                    rows.append([src,int(e[v]>right),ea.addr_cost(address[v])-1,len(uses),*uses,*base])
                interior=prices[left+1:right]
                offset=int(np.diff(pref,axis=0).sum(axis=0)[:7] @ np.arange(1,14,2)-constant.sum())
                packet=[[m,len(rows),a.beam,a.keep,a.band,offset,a.penalty,a.step_penalty],frozen,*rows,*interior]
                solver.stdin.write(''.join(' '.join(map(str,row))+'\n' for row in packet))
                solver.stdin.flush()
                for line in solver.stdout:
                    tag,*parts=line.split()
                    if tag=='end':
                        totals.update(dict(zip(('transitions','dominance','trimmed'),map(int,parts))))
                        break
                    price,excess,distance,*order=map(int,parts)
                    if a.band==0:
                        assert price==seed_bound,(left,right,price,seed_bound)
                    merit=price+excess*a.penalty+distance*a.step_penalty
                    order=tuple([*range(left),*(left+k for k in order),*range(right,nops)])
                    if order!=tuple(range(nops)):
                        seen[order]=min(merit,seen.get(order,merit))
            solver.stdin.close()
        print(m,len(seen),dict(totals),flush=True)
    counts=Counter()
    best=9999
    for idx,(order,price) in enumerate(sorted(seen.items(),key=lambda p:p[1])[:a.polish],1):
        q=ea.canonicalize_ssa(ea.SSAProgram([pg.ops[k] for k in order],pg.outputs))
        placement,cost,optimal=ea.solve_tier_exact(q,cutoff=666,max_tier=8,time_limit=0.45)
        counts[cost,bool(placement),optimal]+=1
        if placement and cost<best:
            best=cost
            ir=ea.emit_ir_from_ssa(q,placement)
            assert ea.verify_and_score_ir(ir)==cost
            (WORK/f'{a.prefix}_{cost}.ir').write_text(ir)
            print('best',cost,'merit',price/dual.SCALE,flush=True)
        if idx%100==0:
            print(idx,dict(counts),flush=True)
    print('done', len(seen),dict(counts),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('seed',type=Path)
    p.add_argument('widths',type=int,nargs='+')
    p.add_argument('--beam',type=int,default=100)
    p.add_argument('--keep',type=int,default=5)
    p.add_argument('--stride',type=int,default=3)
    p.add_argument('--band',type=int,default=12)
    p.add_argument('--lo',type=int,default=0)
    p.add_argument('--hi',type=int,default=200)
    p.add_argument('--polish',type=int,default=300)
    p.add_argument('--penalty',type=int,default=500)
    p.add_argument('--step-penalty',type=int,default=45)
    p.add_argument('--prefix',default='relaxed')
    run(p.parse_args())

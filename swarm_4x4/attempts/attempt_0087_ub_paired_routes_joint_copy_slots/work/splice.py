"""Mix arithmetic orders from distance-separated ties and reprice all routes."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import os
import multiprocessing as mp
from pathlib import Path
import random

from search import W,A,ea,Model,menu,previous_dual,search

def signature(path):
    p,_=ea.parse_ir_to_ssa(path.read_text())
    sem=ea.decompile_semantics(p)
    labels={v:sem[v] for v in range(32)}
    ops=[]
    for o in p.ops:
        if o.code=="copy":
            labels[o.dest]=labels[o.srcs[0]]
            continue
        ss=tuple(labels[v] for v in o.srcs)
        if o.code in {"mul","add"}:
            ss=tuple(sorted(ss))
        label=(o.code,ss)
        labels[o.dest]=label
        ops.append((label,o.code,ss))
    return ops,tuple(labels[v] for v in p.outputs),labels

def make(q, basis, outputs, inputs):
    roots=dict(inputs)
    ops=[]
    for key in q:
        code,operands=basis[key]
        if not all(x in roots for x in operands):
            return
        i=len(ops)+32
        ops.append(ea.SSAOp(code,i,tuple(roots[x] for x in operands)))
        roots[key]=i
    p=ea.SSAProgram(ops,tuple(roots[x] for x in outputs))
    n,b,e,r,cl,peak=ea.extract_liveness_and_cliques(p)
    if peak>49:
        return
    return p

def build(seed,candidate_paths,limit):
    rng=random.Random(87)
    ops,outputs,labels=signature(seed)
    basis={label:(code,ss) for label,code,ss in ops}
    reference=[o[0] for o in ops]
    base_idx={key:i for i,key in enumerate(reference)}
    inputs={labels[i]:i for i in range(32)}
    seen={tuple(reference)}
    proposals=[]
    for path in candidate_paths:
        other,outs,_=signature(path)
        other=[o[0] for o in other]
        if set(other)!=set(basis) or outs!=outputs or other==reference:
            continue
        for _ in range(15):
            begin=rng.randrange(0,100)
            end=rng.randrange(begin+6,min(112,begin+38)+1)
            patch=other[begin:end]
            used=set(patch)
            q=tuple([x for x in reference[:begin] if x not in used]+patch+
                    [x for x in reference[begin:] if x not in used])
            if q in seen:
                continue
            seen.add(q)
            changed=sum(x!=y for x,y in zip(reference,q))
            if changed>46:
                continue
            p=make(q,basis,outputs,inputs)
            if p is None:
                continue
            ass,score,opt=ea.solve_tier_exact(p,max_tier=7,time_limit=.12)
            if not ass:
                continue
            ir=ea.emit_ir_from_ssa(p,ass)
            stage=W/"splice_scout.ir"
            stage.write_text(ir)
            extra=menu(stage,"all")
            model=Model(stage,extra)
            dual=previous_dual(model)
            lb=float(model.price(dual,2)[0].sum()-dual@model.cap)
            if lb<=664.00001:
                proposals.append((abs(lb-660),score,rng.random(),ir,changed))
    print("splice scouting",len(seen),len(proposals),flush=True)
    proposals.sort()
    return proposals[:limit]

def run(task):
    i,(_,seed_cost,_,ir,changed)=task
    file=W/f"splice_seed_{i:03}.ir"
    file.write_text(ir)
    print("splice_seed",i,seed_cost,changed,flush=True)
    return search(file,menu(file,"all"),2,85,f"splice_{i:03}",cutoff=664)

if __name__=="__main__":
    paths=sorted(W.glob("focus_*_selected_665.ir"))
    paths.extend(sorted(W.glob("mut_3_*_seed.ir")))
    paths.extend(sorted(next(A.glob("attempt_0076*/work")).glob("mosaic*665.ir")))
    paths.extend(sorted(next(A.glob("attempt_0075*/work")).glob("s7501*.ir"))[::4])
    proposals=build(W/"control.ir",paths,45)
    with ProcessPoolExecutor(max_workers=2,mp_context=mp.get_context("spawn")) as pool:
        for ans in pool.map(run,enumerate(proposals)):
            if ans[-1]<665:
                pool.shutdown(wait=False,cancel_futures=True)
                break

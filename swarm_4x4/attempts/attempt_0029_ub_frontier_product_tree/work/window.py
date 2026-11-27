"""Optimize local operation times and exact tier assignment around moved products."""
from collections import Counter
import json
from multiprocessing import Pool
import sys

from ortools.sat.python import cp_model

from frontier import Seed, W, ea
from joint import fingerprint


def identity(seed, v):
    op=seed.ops[v]
    if op.code=='mul':
        return frozenset((tuple(seed.roots[s] for s in op.srcs),))
    assert op.code=='add'
    return frozenset.union(*(identity(seed,s) for s in op.srcs))


def spec(path, seed, trial):
    ids = path.stem.split('_')
    if path.parent.name=='swap':
        m, n, c = int(ids[1]),int(ids[3]),int(ids[5])
        movers=(m,n)
    else:
        m,c=int(ids[2]),int(ids[3])
        movers=(m,)
    orig = {identity(trial,v):v for v,o in trial.ops.items() if o.code!='copy'}
    mobile=[orig[identity(seed,m)] for m in movers]
    boundary=orig.get(identity(seed,c))
    constraints=[]
    for m in mobile:
        if boundary is not None:
            constraints.append(tuple(sorted((m,boundary))))
        owner=next(i for i,(ms,_,_) in trial.parts.items() if m in ms)
        _,adds,_=trial.parts[owner]
        constraints.extend(tuple(sorted((m,a))) for a in adds[:-1])
    if boundary is not None:
        mobile.append(boundary)
    return mobile, constraints


def solve(name,path,radius,target,limit,out):
    ir=path.read_text()
    pg, phys=ea.parse_ir_to_ssa(ir)
    trial=Seed(ir)
    if path.stem==name:
        mobile = [v for v in trial.cuts if 60 <= v <= 70]
        order_constraints=[]
    else:
        mobile,order_constraints=spec(path,Seed((W/(name+'.ir')).read_text()),trial)
    n=len(pg.ops)+32
    model=cp_model.CpModel()
    move={v for v in trial.ops if any(abs(v-p)<=radius for p in mobile)}
    p={v:model.NewIntVar(max(32,v-radius),min(n-1,v+radius),f'p{v}')
       if v in move else v for v in trial.ops}
    model.AddAllDifferent(list(p.values()))
    for a,b in order_constraints:
        model.Add(p[a]<p[b])
    # Preserve the product order selected by the frontier generator.
    muls=[o.dest for o in pg.ops if o.code=='mul']
    for a,b in zip(muls,muls[1:]):
        model.Add(p[a]<p[b])
    readers=[[] for _ in range(n)]
    for o in pg.ops:
        for v in o.srcs:
            readers[v].append(p[o.dest])
            if v>=32:
                model.Add(p[v]<p[o.dest])
    for v in pg.outputs:
        readers[v].append(n)
    xs=[[model.NewBoolVar(f'x{v}_{j}') for j in range(7)] for v in range(n)]
    iv=[[] for _ in range(7)]
    for v in range(n):
        model.AddExactlyOne(xs[v])
        begin=p[v] if v>=32 else 31
        candidates=readers[v]
        assert candidates
        if len(candidates)==1:
            end=candidates[0]
        elif all(isinstance(q,int) for q in candidates):
            end=max(candidates)
        else:
            end=model.NewIntVar(32,n,f'end{v}')
            model.AddMaxEquality(end,candidates)
        span=model.NewIntVar(1,n-31,f'span{v}')
        model.Add(span==end-begin)
        for j in range(7):
            iv[j].append(model.NewOptionalIntervalVar(begin,span,end,xs[v][j],f'i{v}_{j}'))
            model.AddHint(xs[v][j],j+1==ea.addr_cost(phys[v]))
        if v in move:
            model.AddHint(p[v],v)
    for j in range(7):
        model.AddCumulative(iv[j],[1]*n,2*j+1)
    objective=sum((j+1)*len(readers[v])*x for v,row in enumerate(xs) for j,x in enumerate(row))
    model.Add(objective<=target)
    model.Minimize(objective)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=limit
    solver.parameters.num_search_workers=1
    status=solver.Solve(model)
    row=dict(seed=name,path=path.name,radius=radius,mobile=len(move),target=target,
             status=solver.StatusName(status),branches=solver.NumBranches(),time=solver.WallTime())
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        order=sorted(trial.ops,key=lambda v:solver.Value(p[v]) if v in move else v)
        new=ea.canonicalize_ssa(ea.SSAProgram([trial.ops[v] for v in order],pg.outputs))
        tier=[next(j+1 for j,x in enumerate(xs[v]) if solver.Value(x)) for v in list(range(32))+order]
        nv,b,e,r,_,_=ea.extract_liveness_and_cliques(new)
        ir=ea.emit_ir_from_ssa(new,ea.color_tiers_fast(nv,b,e,r,tier))
        score=ea.verify_and_score_ir(ir)
        assert score==round(solver.ObjectiveValue())<=target
        res=out/f'{radius}_{path.name}'
        res.write_text(ir)
        row.update(verified_score=score,output=res.name)
    return row


def solve_star(args):
    return solve(*args)

if __name__=='__main__':
    workers,count=map(int,sys.argv[1:3])
    out=W/'window'
    out.mkdir(exist_ok=True)
    found=[]
    for path in map(W.joinpath,sys.argv[3:]):
        for line in path.read_text().splitlines():
            row=json.loads(line)
            for score,fn,_ in row.get('verified',[]):
                found.append((score,path.with_suffix('')/fn,row['seed']))
    tasks=[]
    for radius in (4,7):
        for name,target in [('incumbent',666),('outer',670)]:
            tasks.append((name,W/(name+'.ir'),radius,target,10,out))
    seen=set()
    counts=Counter()
    for score,path,name in sorted(found):
        key=(name,fingerprint(path.read_text()))
        if key in seen or counts[name]>=count:
            continue
        seen.add(key)
        counts[name]+=1
        for radius in (4,7):
            tasks.append((name,path,radius,666 if name=='incumbent' else 670,7,out))
    with Pool(workers) as pool:
        for row in pool.imap_unordered(solve_star,tasks):
            print(json.dumps(row),flush=True)

"""Use exact clique-capacity assignments on the best rank-63 block placements."""
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from pathlib import Path
from time import perf_counter
from math import isqrt
import json,sys
from ortools.sat.python import cp_model
from insert import w,_parse,score_4x4
def check(path):
    text=path.read_text();inputs,ops,outs=_parse(text);n=len(ops);size=n+32
    mem={a:i for i,a in enumerate(inputs)};hint=list(inputs);reads=Counter();last=[-1]*size;birth=[0]*size;dag=[]
    for i,(op,args) in enumerate(ops):
        dst,*src=args
        if op!='copy' and len(src)==1:src.insert(0,dst)
        values=[mem[a] for a in src];reads.update(values)
        for a in values:last[a]=i
        v=i+32;dag.append((op,values));mem[dst]=v;hint.append(dst);birth[v]=i+1
    ends=[mem[a] for a in outs];reads.update(ends)
    for a in ends:last[a]=n
    model=cp_model.CpModel();flags=[[model.new_bool_var('') for k in range(8)] for _ in range(size)]
    for v in range(size):
        model.add_exactly_one(flags[v])
        for k in range(8):model.add_hint(flags[v][k],int(k==isqrt(hint[v]-1)))
    sets={tuple(v for v in range(size) if birth[v]<=i<=last[v]) for i in range(n+1)}
    masks={k:sum(1<<i for i in k) for k in sets}
    for key,m in masks.items():
        if any(m!=other and m&other==m for other in masks.values()):continue
        for k in range(8):model.add(sum(flags[v][k] for v in key)<=2*k+1)
    model.minimize(sum(reads[v]*(k+1)*flags[v][k] for v in range(size) for k in range(8)))
    solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=2.5;solver.parameters.num_workers=1
    result=solver.solve(model);ret=dict(file=path.name,status=solver.status_name(result),restricted_lower_bound=solver.best_objective_bound)
    if result not in (cp_model.FEASIBLE,cp_model.OPTIMAL):return ret,None
    cells=[-1]*80;addr=[0]*size
    for v in sorted(range(size),key=birth.__getitem__):
        k=next(k for k in range(8) if solver.value(flags[v][k]))
        a=next(a for a in range(k*k+1,(k+1)**2+1) if cells[a]<birth[v]);addr[v]=a;cells[a]=last[v]
    csv=lambda arr:','.join(map(str,arr))
    ir='\n'.join([csv(addr[:32]),*[op+' '+csv([addr[i+32],*[addr[v] for v in values]]) for i,(op,values) in enumerate(dag)],csv([addr[v] for v in ends])])+'\n'
    ret['score']=score_4x4(ir);assert ret['score']==round(solver.objective_value)
    return ret,ir
if __name__=='__main__':
    candidates=sorted((w/'finalists').glob('*.ir'),key=lambda path:int(path.stem.split('-')[-1]))[:24]
    top=score_4x4((w/'exact.ir').read_text());rows=[];start=perf_counter()
    with ProcessPoolExecutor(4) as jobs:
        for row,ir in jobs.map(check,candidates):
            rows.append(row)
            if ir and row['score']<top:top=row['score'];(w/'batch-winner.ir').write_text(ir)
    result=dict(rows=rows,elapsed=perf_counter()-start,best=top)
    (w/'batch.json').write_text(json.dumps(result)+'\n')
    print(top,len(rows),Counter(r['status'] for r in rows),result['elapsed'])

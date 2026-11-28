from pathlib import Path
import json,sys
w=Path(__file__).resolve().parent;sys.path.insert(0,str(next(w.parents[1].glob('attempt_0139_*/work'))))
from panels import ea
from certify_panels import lower_bound
def metrics(ir, targets=None):
    pr,_=ea.parse_ir_to_ssa(ir);sem=ea.decompile_semantics(pr)
    ops=ir.splitlines()[1:-1]; birth={}; spans={}; high=[]
    for i,(op,line) in enumerate(zip(pr.ops,ops)):
        if op.code=='mul':birth[op.dest]=i
        if op.code=='add':
            raw=[int(s) for s in line.split()[1].split(',')[1:]]
            for src,addr in zip(op.srcs,raw):
                if src in birth:
                    key=tuple(sem[src]);spans[key] = i-birth[src]
                    if addr>25:high.append(key)
    t=high if targets is None else targets
    return t,sum(spans[k] for k in t),pr
b=(w/'control.ir').read_text();keys,total,control=metrics(b)
assert len(keys)==9
best=None;results=[]
for file in sorted(w.glob('rank_*.ir')):
    ir=file.read_text();_,_,p=metrics(ir,keys)
    if p==control:continue
    alloc,cost,exact=ea.solve_tier_exact(p,max_tier=8,time_limit=1.5)
    assert alloc and exact
    rep=ea.emit_ir_from_ssa(p,alloc);assert ea.verify_and_score_ir(rep)==cost
    _,n,_=metrics(rep,keys)
    results.append((cost,n,file.name))
    if best is None or (cost,n,file.name)<best:
        best=(cost,n,file.name);(w/'selected.ir').write_text(rep)
_,_,winner=metrics((w/'selected.ir').read_text(),keys)
out={'control_lifetimes':total,'best':best,'range':(min(r[1] for r in results),max(r[1] for r in results)),
    'source_tags':keys,'fixed_schedule_integer_dual':lower_bound(winner)}
assert out['fixed_schedule_integer_dual']==best[0]
(w/'transfer.json').write_text(json.dumps(out,indent=2)+'\n');print(out)

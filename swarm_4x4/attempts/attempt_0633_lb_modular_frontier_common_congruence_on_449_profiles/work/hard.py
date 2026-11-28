import json,sys,time
from propagate import w,attempts,inventory,model,sparse,propagate
from low import Strong,exact
case=[36,51,0,1738,0,0,30,21,[]]
use_symmetry=bool(int(sys.argv[1]))
rows,box,roles=model(case,inventory(case),use_symmetry)
new,domain,transform=propagate(sparse(rows),box,True)
solver=Strong(new,domain,roles);t=time.perf_counter();proof=solver.node(5000)
if proof:exact.verify(new,domain,proof)
res=dict(case=case,with_symmetry=use_symmetry,nodes=solver.nodes,seconds=time.perf_counter()-t,proof=proof)
(w/f'hard-{int(use_symmetry)}.json').write_text(json.dumps(res,separators=(',',':'))+'\n')
print(bool(proof),solver.nodes,res['seconds'],flush=True)

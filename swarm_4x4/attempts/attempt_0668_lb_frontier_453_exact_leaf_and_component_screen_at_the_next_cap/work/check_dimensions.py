"""Check the component packing independently with exact CP-SAT and binary generator matrices."""
from code_bounds import local, w
from collections import Counter
from ortools.sat.python import cp_model
import json,random,time
begin=time.perf_counter()
rng=random.Random(668);valid=0
for _ in range(30000):
    dim=rng.randrange(1,8);n=rng.randint(max(4,dim),min(24,dim+12))
    cols=[rng.randrange(1<<dim) for _ in range(n)]
    if min(sum((f&a).bit_count()%2 for a in cols) for f in range(1,1<<dim))>=4:
        valid+=1;assert local(dim,n,True)<=len(set(cols)-{0})
results=[]
for p,d,kmin,fmax in ((38,46,11,0),(39,46,12,2),(40,44,12,2)):
    # Independent integer inventory: multiplicity of each component type, one auxiliary.
    model=cp_model.CpModel();groups=[];aux=[]
    for optional in (False,True):
        candidates=aux if optional else groups
        for dim in range(0 if optional else 1,33):
            for n in range(2*p+1):
                if n<dim or dim==0 and n!=0:continue
                u=local(dim,n,True)
                if u>min(d,n):continue
                count=model.new_int_var(0,1 if optional else 32,'')
                candidates.append((dim,n,u,count))
    model.add(sum(x for s,n,u,x in aux)==1)
    model.add(sum(x for s,n,u,x in groups)>=kmin)
    model.add(sum(x for s,n,u,x in groups if s==1)<=fmax)
    model.add(sum(s*x for s,n,u,x in aux+groups)==32)
    model.add(sum(n*x for s,n,u,x in aux+groups)<=2*p)
    model.minimize(sum(u*x for s,n,u,x in aux+groups))
    solver=cp_model.CpSolver();solver.parameters.num_workers=1;status=solver.solve(model)
    assert status==cp_model.OPTIMAL and solver.objective_value>d
    results.append(dict(products=p,available=d,required=int(solver.objective_value),status=solver.status_name(status)))
print(json.dumps({'random_codes':30000,'valid_distance_four':valid,'independent_class_minima':results,'seconds':time.perf_counter()-begin}))

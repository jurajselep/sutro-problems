"""Find a degree/tag histogram that defeats a pure K=489 counting argument."""
from itertools import combinations
from pathlib import Path
import json
from ortools.sat.python import cp_model
from time import perf_counter
I=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
def bit(f,t):return (f&t).bit_count()%2
T=range(1,16)
M=cp_model.CpModel()
L={t:M.new_int_var(0,28,f"leaf{t}") for t in T}
pairs=list(combinations(T,2))
J={r:M.new_int_var(0,22,f'joint{r}') for r in pairs}
M.add(sum(L.values())==28)
M.add(sum(J.values())==22)
for t in T:
    ed=M.new_int_var(0,36,f'edges{t}')
    M.add(L[t]+sum(n for r,n in J.items() if t in r)==2*ed)
Bad={f:M.new_bool_var(f'bad{f}') for f in T}
Active={f:M.new_int_var(32,40,f'active{f}') for f in T}
for f in T:
    M.add(Active[f]==sum(x*bit(f,t) for t,x in L.items())+
          sum(x*(bit(f,a)|bit(f,b)) for (a,b),x in J.items()))
    M.add(Active[f]>=33).only_enforce_if(Bad[f])
    M.add(Active[f]==32).only_enforce_if(~Bad[f])
for t,l in L.items():
    present=M.new_bool_var(f'present{t}')
    M.add(l==0).only_enforce_if(~present)
    M.add(l>=1).only_enforce_if(present)
    for f,g,h in combinations([u for u in T if bit(u,t)],3):
        if I[f]^I[g]^I[h]==0:
            M.add_bool_or([Bad[f],Bad[g],Bad[h],~present])
# A three-dimensional affine output-character space has eight points with XOR zero.
# This first pattern is searched as an example, then independently checked.
target=set(range(1,16,2))
for f in T:M.add(Bad[f]==int(f in target))
M.add(L[1]>=1)
slv=cp_model.CpSolver(); slv.parameters.num_search_workers=2; slv.parameters.max_time_in_seconds=18; slv.parameters.random_seed=2
start=perf_counter(); status=slv.solve(M)
result={'status':slv.status_name(status),'seconds':perf_counter()-start,'D':50,'P':36,'c':0}
if status in [cp_model.OPTIMAL,cp_model.FEASIBLE]:
    counts={t:slv.value(v) for t,v in L.items()}; js={r:slv.value(v) for r,v in J.items()}
    vals={f:sum(n*bit(f,t) for t,n in counts.items())+sum(n*(bit(f,a)|bit(f,b)) for (a,b),n in js.items()) for f in T}
    assert sum(counts.values())==28 and sum(js.values())==22 and sum(vals.values())==488 and min(vals.values())>=32
    for t in T:
        assert (counts[t]+sum(n for r,n in js.items() if t in r))%2==0
        if counts[t]:
            for u,v,w in combinations([f for f in T if bit(f,t)],3):
                assert I[u]^I[v]^I[w] or max(vals[u],vals[v],vals[w])>32
    result.update(leaf={t:v for t,v in counts.items() if v},joint={str(k):v for k,v in js.items() if v},active=vals)
Path(__file__).with_name('threshold_barrier.json').write_text(json.dumps(result,indent=2)+'\n')
print(result)

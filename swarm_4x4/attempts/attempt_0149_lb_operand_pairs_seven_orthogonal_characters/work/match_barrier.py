"""Match the saved histogram's physical edge ends and test binary adjacency ranks on all characters."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from time import perf_counter
from ortools.sat.python import cp_model
import ast,json
work=Path(__file__).resolve().parent
hist=json.loads((work/'threshold_barrier.json').read_text())
V=[(int(t),) for t,n in hist['leaf'].items() for _ in range(n)]
V += [ast.literal_eval(k) for k,n in hist['joint'].items() for _ in range(n)]
T=range(1,16)
bit=lambda f,t:(f&t).bit_count()%2
between=defaultdict(list)
for x,ts in enumerate(V):
    for t in ts:between[t].append(x)
M=cp_model.CpModel()
wire={}
for t,vs in between.items():
    for i,j in combinations(vs,2):wire[t,i,j]=M.new_bool_var(f'e{t}_{i}_{j}')
    for i in vs:M.add_exactly_one(e for (u,x,y),e in wire.items() if t==u and i in (x,y))
# A selected support of size 32 requires a perfect matching. With size 33,
# at least 32 vertices must be matchable; an odd-dimensional vertex remains.
for f in T:
    active=[i for i,ts in enumerate(V) if any(bit(f,t) for t in ts)]
    em={k:M.new_bool_var(f'p{f}_{k}') for k in wire if bit(f,k[0])}
    for k,y in em.items(): M.add_implication(y,wire[k])
    for v in active:
        incident=[x for (_,i,j),x in em.items() if i==v or j==v]
        if len(active)==32:M.add_exactly_one(incident)
        else:M.add_at_most_one(incident)
    M.add(sum(em.values())==16)

def rank(rows):
    piv={}
    for x in rows:
        while x:
            k=x.bit_length()
            if k not in piv:piv[k]=x;break
            x^=piv[k]
    return len(piv)
def evaluate(edges):
    ranks={}
    for f in T:
        ns=[0]*len(V)
        for t,a,b in edges:
            if bit(f,t):ns[a]^=1<<b;ns[b]^=1<<a
        ranks[f]=rank(ns)
    return ranks

start=perf_counter();iterations=0; best=0;answer={}
slv=cp_model.CpSolver();slv.parameters.num_search_workers=2;slv.parameters.random_seed=5
while (left:=15-(perf_counter()-start))>0:
    slv.parameters.max_time_in_seconds=left
    status=slv.solve(M)
    if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        answer['solver']=slv.status_name(status);break
    iterations+=1
    edges=[k for k,v in wire.items() if slv.value(v)]
    ranks=evaluate(edges)
    score=sum(v>=32 for v in ranks.values())
    if score>best:
        best=score;answer.update(edges=edges,ranks=ranks)
    if score==15:
        answer['solver']='all_rank_constraints_passed';break
    # Every singular cycle of a good character is forbidden regardless of the
    # rest of the wiring. Find active cycle components and forbid that choice.
    cut=False
    for f,r in ranks.items():
        if r==32:continue
        active=[e for e in edges if bit(f,e[0])]
        adj=defaultdict(list)
        for e in active:
            _,a,b=e;adj[a].append(e);adj[b].append(e)
        unseen=set(adj)
        while unseen:
            todo=[unseen.pop()];nodes=set(todo);es=set()
            while todo:
                a=todo.pop()
                for e in adj[a]:
                    es.add(e);b=e[2] if e[1]==a else e[1]
                    if b in unseen:unseen.remove(b);nodes.add(b);todo.append(b)
            if len(es)==len(nodes) and (len(nodes)%2==0 or int(hist['active'][str(f)])==32):
                M.add(sum(wire[e] for e in es)<=len(es)-1);cut=True
    if not cut:
        M.add(sum(wire[e] for e in edges)<=len(edges)-1)
answer.update(wiring_candidates=iterations,seconds=perf_counter()-start,best_full_rank_characters=best)
(work/'matched_barrier.json').write_text(json.dumps(answer,indent=2)+'\n')
print({k:v for k,v in answer.items() if k not in ('edges','ranks')})

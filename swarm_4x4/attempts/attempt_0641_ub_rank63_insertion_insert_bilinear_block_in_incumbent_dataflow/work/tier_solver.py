"""Optimize fixed-order tier assignment with exact interval capacity constraints."""
from collections import Counter
from pathlib import Path
from time import perf_counter
from ortools.sat.python import cp_model
import json,sys
w=Path(__file__).resolve().parent
lines=(w/'dag.txt').read_text().splitlines();n=int(lines[0]);size=n+32
src=[tuple(int(a) for a in s.split() if int(a)>=0) for s in lines[1:n+1]]
exits=list(map(int,lines[n+1].split()));warm=(w/'final-layout.txt').read_text().splitlines()
order=list(map(int,warm[1].split()));hint=list(map(int,warm[2].split()))
last=[-1]*size;birth=[0]*size;reads=Counter(exits)
for t,v in enumerate(order):
    birth[v]=t+1
    for a in src[v-32]:last[a]=t;reads[a]+=1
for v in exits:last[v]=n
m=cp_model.CpModel();K=range(1,9)
x=[[m.new_bool_var('') for k in K] for v in range(size)]
for v in range(size):
    m.add_exactly_one(x[v])
    for k in K:m.add_hint(x[v][k-1],int(k==hint[v]))
all_live={tuple(v for v in range(size) if birth[v]<=t<=last[v]) for t in range(n+1)}
maximal=[s for s in all_live if not any(len(y)>len(s) and set(s).issubset(y) for y in all_live)]
for s in maximal:
    for k in K:m.add(sum(x[v][k-1] for v in s)<=2*k-1)
m.minimize(sum(reads[v]*k*x[v][k-1] for v in range(size) for k in K))
s=cp_model.CpSolver();s.parameters.num_workers=4;s.parameters.max_time_in_seconds=50
t=perf_counter();status=s.solve(m);elapsed=perf_counter()-t
res=dict(status=s.status_name(status),cost=s.objective_value,best_bound=s.best_objective_bound,seconds=elapsed,branches=s.num_branches,distinct_overlap_cliques=len(maximal))
if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
    tiers=[next(k for k in K if s.value(x[v][k-1])) for v in range(size)]
    (w/'exact-layout.txt').write_text(str(round(s.objective_value))+'\n'+' '.join(map(str,order))+'\n'+' '.join(map(str,tiers))+'\n')
(w/'tier-solver.json').write_text(json.dumps(res)+'\n');print(res)

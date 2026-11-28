"""Maximize total permitted failed leaves per one coset, retaining all Fourier plane equations."""
from census import *
def maximum(v):
 p,d,c,h,u,spare,L,n2,more=v
 assert u==spare==0 and all(k==4 for k in more)
 m=cp_model.CpModel()
 good={t:max(q.bit_count() for q in FM[t] if not q&~h) for t in F if any(not q&~h for q in FM[t])}
 leaf={t:m.new_int_var(0,L,'') for t in good};m.add(sum(leaf.values())==L)
 joint={(a,b):m.new_int_var(0,n2,'') for a,b in combinations(F,2)}
 m.add(sum(joint.values())==n2)
 # Degree-four full rank contributes -1 to each nontrivial Fourier coefficient.
 for t in F:
  rhs=32-2*(h.bit_count()-2*(VS[t]&h).bit_count())-len(more)
  m.add(8*leaf.get(t,0)+4*sum(n for (a,b),n in joint.items() if t in (a,b,a^b))==rhs)
 # At degree 4, we first relax actual tag-list membership and permit arbitrary four distinct tags;
 # this is used only to upper-bound, and the small targets in question have no degree-four vertices.
 st={t:sum(n for (a,b),n in joint.items() if t in (a,b))+leaf.get(t,0) for t in F}
 if not more:
  for t in F:m.add(st[t]==2*m.new_int_var(0,p,''))
 score=sum(leaf[t]*cost for t,cost in good.items());m.maximize(score)
 slv=cp_model.CpSolver();slv.parameters.num_search_workers=1;slv.parameters.max_time_in_seconds=10
 s=slv.solve(m)
 return dict(mask=h,group=v[:3],status=slv.status_name(s),allowed=good,objective=int(slv.objective_value),upper=slv.best_objective_bound,
        leaf={t:slv.value(var) for t,var in leaf.items()} if s in (cp_model.OPTIMAL,cp_model.FEASIBLE) else {})
if __name__=='__main__':
 for ln in (W/'paired.jsonl').read_text().splitlines():
  q=json.loads(ln)
  if q['status']=='OPTIMAL':print(json.dumps(maximum(q['case'])),flush=True)

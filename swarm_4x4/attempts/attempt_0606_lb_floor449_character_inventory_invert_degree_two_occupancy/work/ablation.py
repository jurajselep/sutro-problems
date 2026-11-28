from inventory import *
from ortools.sat.python import cp_model
from itertools import product
from time import monotonic
def run(paired,rank,syms,checks,quota):
 m=cp_model.CpModel();y={z:m.new_int_var(0,9,'') for z in pairs};ls={t:m.new_int_var(0,4,'') for t in good}
 m.add(sum(y.values())==21);m.add(sum(ls.values())==30)
 def points(z):a,b=z[0][0],z[1][0];return (a,b,a^b)
 for t in F:m.add(2*ls.get(t,0)+sum(x for z,x in y.items() if t in points(z))==W[t])
 if paired:
  E={}
  for a in set(leaf)|{b for z in pairs for b in z}:
   E[a]=m.new_int_var(0,4,'')
   m.add(2*E[a]==sum(x for z,x in y.items() if a in z)+(ls[a[0]] if a in leaf else 0))
  if rank:
   for f in F:m.add(sum(x for a,x in E.items() if v(f,a[0]))>=16)
  if checks:
   for a,b in product([1,2,4,8],repeat=2):m.add(sum(x for (t,l),x in E.items() if t&a and l&b)==2*m.new_int_var(0,18,''))
 if syms:
  from solve import symmetries
  for perm,_ in symmetries():
   m.add(sum((ls[t]-ls[perm[t]])*5**i for i,t in enumerate(sorted(good)))>=0)
 s=cp_model.CpSolver();s.parameters.num_workers=2;s.parameters.max_time_in_seconds=quota
 st=monotonic();status=s.solve(m)
 return dict(paired=paired,rank=rank,syms=syms,checksum=checks,status=s.status_name(status),ms=round(1000*(monotonic()-st)))
if __name__=='__main__':
 with (work/'ablation.jsonl').open('w') as out:
  for a in [(0,0,0,0),(1,0,0,0),(1,1,0,0),(1,0,1,0),(1,0,0,1),(1,1,1,1)]:
   r=run(*a,12);out.write(json.dumps(r)+'\n');out.flush();print(r,flush=True)

"""Independent SCIP integer model using direct incidences and exact selected-vertex counts."""
from collections import defaultdict
from time import monotonic
from ortools.linear_solver import pywraplp
from solve import symmetries
from inventory import *
def run(limit=90):
    s=pywraplp.Solver.CreateSolver('SCIP')
    s.SetNumThreads(1);s.SetTimeLimit(1000*limit)
    lf={a:s.IntVar(0,4,'') for a in leaf};y={z:s.IntVar(0,21,'') for z in pairs}
    e={a:s.IntVar(0,4,'') for a in set(leaf)|set(x for z in pairs for x in z)}
    s.Add(sum(lf.values())==30);s.Add(sum(y.values())==21);s.Add(sum(e.values())==36)
    for a,num in e.items():s.Add(2*num==lf.get(a,0)+sum(n for z,n in y.items() if a in z))
    for f in F:
        got=sum(n for (t,l),n in lf.items() if v(f,t))
        got+=sum(n for ((t,_),(u,_)),n in y.items() if v(f,t) or v(f,u))
        s.Add(got==32+2*((H>>f)&1))
        s.Add(sum(n for (t,_),n in e.items() if v(f,t))>=16)
    for t in F:
        left=sum(n for (u,l),n in lf.items() if u==t)
        inverses=sum(n for ((a,_),(b,_)),n in y.items() if a^b==t)
        s.Add(2*sum(n for (a,_),n in e.items() if a==t)+left+inverses==W[t])
    for i in (1,2,4,8):
        for j in (1,2,4,8):
            s.Add(sum(n for (t,k),n in e.items() if t&i and k&j)==2*s.IntVar(0,18,''))
    gs=sorted(lf)
    for tp,lp in symmetries():
        s.Add(sum((lf[a]-lf[(tp[a[0]],lp[a[1]])])*5**i for i,a in enumerate(gs))>=0)
    started=monotonic();status=s.Solve()
    names={s.INFEASIBLE:'INFEASIBLE',s.NOT_SOLVED:'NOT_SOLVED',s.FEASIBLE:'FEASIBLE',s.OPTIMAL:'OPTIMAL'}
    out=dict(solver=s.SolverVersion(),status=names.get(status,status),nodes=s.nodes(),seconds=round(monotonic()-started,2))
    (work/'scip.json').write_text(json.dumps(out)+'\n');print(out,flush=True)
if __name__=='__main__':run()

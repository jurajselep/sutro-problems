from ortools.sat.python import cp_model
import sys
def run(extra,report=True):
 m=cp_model.CpModel()
 c,n0,n1,n4,m4,q4,t,p,q1,e4,r9,r16,r25,d,k=(m.new_int_var(0,300,s) for s in 'c n0 n1 n4 m4 q4 t p q1 e4 r9 r16 r25 d k'.split())
 def add(*xs):
  for x in xs:m.add(x)
 def either(x,y):
  b=m.new_bool_var('b');m.add(x).only_enforce_if(b);m.add(y).only_enforce_if(b.Not())
 add(32<=c+n0,31<=c+n1,28<=c+n4,n0+2*p+64<=t,n0+3*p+32<=t,536+5*c<=2*t+2*m4+4*p,p+32<=2*q1,93<=3*n4+m4+3*q4,12<=e4,13<=e4+q4,196<=t+m4,34<=r9,20<=r16,7<=r25)
 either(96<=3*n4+m4+2*q4,q4>=3)
 either(538+5*c<=2*t+2*m4+4*p,408+5*c<=2*n0+2*m4+8*p)
 either(588+3*c<=2*t+2*r9+4*p,522+3*c<=2*t+2*r9+2*p)
 add(k+d>=32,d>=c,k<=n0)
 # maximal possible M_S from known tier cost and exit/untouched budget
 for s,ms in [(4,m4),(9,r9+c-30),(16,r16+c-16),(25,r25+c-7)]:
  if f'm{s}' in extra:add(t+ms+s>=200)
  if f'd{s}' in extra:
   add(608+5*d+2*k<=2*(t+n0)+4*(ms+s)+4*p)
  if f'f{s}' in extra:
   add(544+5*d<=2*(t+ms+s)+4*p)
   either(546+5*d<=2*(t+ms+s)+4*p,416+5*d<=2*(n0+ms+s)+8*p)
 obj=t+n1+p+q1+n4+m4+q4+e4+r9+r16+r25
 m.add(obj<=402)
 fields = [c,p,n4,m4,q4,t,e4]
 class Rows(cp_model.CpSolverSolutionCallback):
  def __init__(self):
   super().__init__()
   self.rows=set()
  def on_solution_callback(self):
   self.rows.add(tuple(self.value(i) for i in fields))
 solver=cp_model.CpSolver()
 solver.parameters.num_workers=1
 solver.parameters.enumerate_all_solutions=True
 rows=Rows()
 solver.solve(m, rows)
 for row in sorted(rows.rows): print(*row)
 return
 if report:print(extra,int(solver.objective_value)+31,[solver.value(i) for i in (c,n0,n1,n4,m4,q4,t,p,q1,e4,r9,r16,r25,d,k)],flush=True)
 return int(solver.objective_value)+31

run(["d4","d9"])

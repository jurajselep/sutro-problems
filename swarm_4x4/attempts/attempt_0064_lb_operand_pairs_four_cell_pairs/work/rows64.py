from ortools.sat.python import cp_model
m=cp_model.CpModel()
names='c n0 n1 n4 m4 q4 t p q1 e4 r9'.split()
vs=[m.new_int_var(0,402,s) for s in names]
c,n0,n1,n4,m4,q4,t,p,q1,e4,r9=vs
def add(*xs):
 for x in xs: m.add(x)
def either(x,y):
 b=m.new_bool_var('b');m.add(x).only_enforce_if(b);m.add(y).only_enforce_if(b.Not())
add(32<=c+n0,31<=c+n1,28<=c+n4,n0+2*p+64<=t,n0+3*p+32<=t,536+5*c<=2*t+2*m4+4*p,p+32<=2*q1,93<=3*n4+m4+3*q4,12<=e4,13<=e4+q4,196<=t+m4,34<=r9)
either(96<=3*n4+m4+2*q4,q4>=3)
either(538+5*c<=2*t+2*m4+4*p,408+5*c<=2*n0+2*m4+8*p)
either(588+3*c<=2*t+2*r9+4*p,522+3*c<=2*t+2*r9+2*p)
add(656+3*c<=2*t+2*n0+4*m4+4*p,756<=2*t+2*n0+4*r9+c+4*p)
add(528+5*c<=4*(n1+m4+q1)+6*p)
obj=t+n1+p+q1+n4+m4+q4+e4+r9
m.add(obj<=378)
import sys
if "--lost-charge" in sys.argv:
 m.add(532+5*c<=4*(n1+m4+q1)+6*p)
if "--nine-cell" in sys.argv:
 m.add(m4+25<=r9)
if "--address-one" in sys.argv:
 m.add(m4+n1-n4<=n0-n1)
class Rows(cp_model.CpSolverSolutionCallback):
 def on_solution_callback(self):
  row=[self.value(v) for v in vs]
  if tuple(row) not in seen:
   seen.add(tuple(row))
   print(*row, "slack", 4*(row[2]+row[4]+row[8])+6*row[7]-528-5*row[0])
seen=set()
s=cp_model.CpSolver()
s.parameters.enumerate_all_solutions=True
print(names)
print(s.status_name(s.solve(m,Rows())))

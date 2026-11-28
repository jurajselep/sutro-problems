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
d=m.new_int_var(0,256,"D")
add(480+5*c<=4*d+8*p, 2*d+2*p+28<=t+m4)
if 'sat' in __import__('sys').argv:
 either(121<=d+2*p,84<=d+p)
if 'strong' in __import__('sys').argv:
 either(121<=d+2*p,85<=d+p)
w=m.new_int_var(0,70,"cancellation")
add(528+5*c<=4*(n1+m4+q1)+6*p)
import sys
if '9' in sys.argv: add(480+5*c<=4*(9+n1+r9+c-30+w)+8*p)
if 'joint-tiers' in sys.argv: add(191<=t+r9+c-30)
obj=t+n1+p+q1+n4+m4+q4+e4+r9
m.minimize(obj)
s=cp_model.CpSolver()
s.parameters.num_workers=1
print(s.status_name(s.solve(m)),int(s.objective_value)+58)
print(dict(zip(names+['cancel','D'],[s.value(v) for v in vs+[w,d]])))

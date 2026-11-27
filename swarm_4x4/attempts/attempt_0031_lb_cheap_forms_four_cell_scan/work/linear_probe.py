from ortools.sat.python import cp_model
import os
m=cp_model.CpModel()
def var(s):
    return m.new_int_var(0,1000,s)
P,c=var('P'),var('c')
N0,M0,Q0,N1,M1,Q1,N4,M4,Q4 = [var(x) for x in 'N0 M0 Q0 N1 M1 Q1 N4 M4 Q4'.split()]
A0=N0+M0+Q0
A1=N1+M1+Q1
A4=N4+M4+Q4
R4=var('R4')
m.add(R4>=44);m.add(R4>=12+A4)
m.add(P>=30);m.add(M0>=2*P);m.add(M1>=P);m.add(Q0>=64);m.add(Q1>=32)
m.add(N0>=N4);m.add(N1>=N4)
m.add(32<=c+N0);m.add(31<=c+N1)
m.add(480+5*c<=2*A0+4*P)
m.add(544+5*c<=2*(A0+M4+4)+4*P)
m.add(3*N4+M4+Q4>=89)
f=os.environ.get("FLAGS","")
if 'a' in f: m.add(28<=c+N4)
if 'b' in f: m.add(4*N4+M4>=112)
if 'c' in f: m.add(3*N4+M4+3*Q4>=93);m.add(3*N4+M4+4*Q4>=95)
if 'd' in f:
    import sys
    stages=(4,)
    dim=(0,8,12,16,16,20,20,24,24,24,28,28,28,32,32,32,32)
    for s in stages:
        for k in range(17):
            minrw=[]
            for q in range(101):
                w1=max(0,dim[k]-s)
                w2=min(max(0,dim[max(0,16-k-e)]+e-s-q) for e in range(min(s+q,16-k)+1))
                minrw.append(w1+w2+2*(32-s))
            rw=var("rw"); m.add_element(Q4,minrw,rw);m.add(3*N4+M4>=rw)
if 'e' in f:
    b=m.new_bool_var("overwrite")
    m.add(N0>=29).only_enforce_if(b)
    m.add(M4>=1).only_enforce_if(b.Not())
m.minimize(A0+A1+R4+16+15+34+20+7)
s=cp_model.CpSolver();s.parameters.num_workers=1
print(f,s.status_name(s.solve(m)),s.objective_value,[(str(x),s.value(x)) for x in (P,c,N0,M0,Q0,N1,M1,Q1,N4,M4,Q4)])

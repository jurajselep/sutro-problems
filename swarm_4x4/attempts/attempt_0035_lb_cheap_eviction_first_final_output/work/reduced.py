from ortools.sat.python import cp_model
model=cp_model.CpModel()
c,a,b,n,m,q,t,p,e=(model.new_int_var(0,425,v) for v in "cabnmqtpe")
for x in [32<=c+a,31<=c+b,28<=c+n,95<=3*n+m+4*q,a+2*p+64<=t,a+3*p+32<=t,536+5*c<=2*t+2*m+4*p,e>=12,e+q>=13,93<=3*n+m+3*q]:
    model.add(x)
l=model.new_bool_var("single")
model.add(q<=2).only_enforce_if(l)
model.add(q>=3).only_enforce_if(l.Not())
model.add(98<=3*n+m+3*q+2*(e-12)).only_enforce_if(l)
model.minimize(t+b+p+32+n+m+q+e+92)
solver=cp_model.CpSolver()
print(solver.status_name(solver.solve(model)),solver.objective_value)
print([(str(x),solver.value(x)) for x in (c,a,b,n,m,q,t,p,e)])

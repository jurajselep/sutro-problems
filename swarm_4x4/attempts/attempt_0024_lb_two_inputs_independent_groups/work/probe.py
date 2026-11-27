from ortools.sat.python import cp_model
import sys
stages=(0,1,4,9,16,25)
dim=(0,8,12,16,16,20,20,24,24,24,28,28,28,32,32,32,32)
m=cp_model.CpModel()
N,M,Q,E=([[m.new_int_var(0,200, f'{cat}{s}') for s in stages] for cat in 'NMQE'])
for t,s in enumerate(stages):
    m.add(E[t]>=max(0,16-s))
    m.add(4*N[t]+M[t]>=4*(32-s))
    if t:
        for cat in (N,M,Q,E):
            m.add(cat[t-1]>=cat[t])
    for k in (range(17) if str(s) in sys.argv[1:] else []):
        rw = m.new_int_var(0,200,f'rw{s}_{k}')
        minrw = []
        for q in range(201):
            w1 = max(0, dim[k]-s)
            w2 = min(max(0,dim[max(0,16-k-e)]+e-s-q) for e in range(min(s+q,16-k)+1))
            minrw.append(w1+w2+2*(32-s))
        m.add_element(Q[t],minrw,rw)
        m.add(3*N[t]+M[t]>=rw)
    if s==4:
        m.add(3*N[t]+M[t]+3*Q[t]>=93)
        m.add(3*N[t]+M[t]+4*Q[t]>=95)
    if s in (4,9,16):
        m.add(N[t]+M[t]+Q[t]+E[t]>=52-2*s)
m.add(M[0]>=60); m.add(M[1]>=30);m.add(Q[0]>=64);m.add(Q[1]>=32)
b=m.new_bool_var("all_touched")
for t,s in enumerate(stages):
    m.add(N[t]>=32-s).only_enforce_if(b)
m.add(M[0]>=66).only_enforce_if(b.Not())
m.add(M[1]>=33).only_enforce_if(b.Not())
import os
if os.getenv('RANK'):
    r=int(os.environ['RANK'])
    m.add(M[0]>=2*r);m.add(M[1]>=r)
if os.getenv('BRANCH'):
    m.add(b==int(os.environ['BRANCH']))
if os.getenv('TWO'):
    d=m.new_bool_var('two')
    for t,s in enumerate(stages):
        m.add(N[t]>=31-s).only_enforce_if(d.Not())
    m.add(M[0]>=2*int(os.environ['TWO'])).only_enforce_if(d)
    m.add(M[1]>=int(os.environ['TWO'])).only_enforce_if(d)
m.minimize(sum(N+M+Q+E))
sol=cp_model.CpSolver()
sol.parameters.num_workers=1
print(sol.status_name(sol.solve(m)), sol.objective_value)
for s,items in zip(stages,zip(N,M,Q,E)):
    print(s,*[sol.value(x) for x in items])

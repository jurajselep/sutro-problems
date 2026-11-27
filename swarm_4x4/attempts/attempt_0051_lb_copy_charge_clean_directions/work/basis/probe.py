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
case = os.environ.get('CASE','')
if case: m.add(b == int(case))
if os.environ.get('GENERAL'):
    P = m.new_int_var(30,100,'P')
    m.add(M[0] >= 2*P)
    m.add(M[1] >= P)
    m.add(P >= 33).only_enforce_if(b.Not())
    m.add(N[0]+M[0]+Q[0] >= 240 - 2*P)
if os.environ.get('SLACK'):
    c=m.new_int_var(0,32,'c')
    if os.environ.get('C'): m.add(c==int(os.environ['C']))
    for t,s in enumerate(stages):
        m.add(N[t]+c>=32-s)
    m.add(c==0).only_enforce_if(b)
    m.add(c>=1).only_enforce_if(b.Not())
    if os.environ.get('TWO'):
        f=m.new_bool_var('two')
        m.add(c<=1).only_enforce_if(f.Not())
        m.add(c>=2).only_enforce_if(f)
        m.add(P>=34).only_enforce_if(f)
    a=m.new_int_var(0,100,'a')
    m.add(480+5*c <=4*(32+a)+8*P)
    m.add(N[0]+M[0]+Q[0]>=2*(P+32+a))
if os.environ.get('CHEAP'):
    # Additional two-read creations, copies into the first four cells,
    # and essential multiplication reads beyond address four cover all directions.
    L=m.new_int_var(0,100,'L')
    C=m.new_int_var(0,160,'C')
    D=m.new_int_var(32,160,'D')
    m.add(480+5*c <=4*D+8*P)
    m.add(D<=32+L)
    for s in map(int,os.environ['CHEAP'].split(',')):
        m.add(D<=s+L+C+M[stages.index(s)])
    m.add(N[0]+M[0]+Q[0]>=2*(P+32+L)+C)
if os.environ.get('LINEAR'):
    for s in map(int,os.environ['LINEAR'].split(',')):
        m.add(416+5*c+4*32<=2*(N[0]+M[0]+Q[0]+M[stages.index(s)]+s)+4*P)
if os.environ.get('OVERWRITE'):
    untouched = m.new_bool_var("first_overwrite")
    m.add(N[0]>=29).only_enforce_if(untouched)
    m.add(M[2]>=1).only_enforce_if(untouched.Not())
if os.environ.get('FRESH'):
    thirty = m.new_bool_var('thirty')
    m.add(M[0] >= 62).only_enforce_if(thirty.Not())
    m.add(M[1] >= 31).only_enforce_if(thirty.Not())
    m.add(N[0]+M[0]+Q[0] >= 180).only_enforce_if(thirty)
m.add(Q[0] >= P + 32)
tight = m.new_bool_var("tight_cover")
t0 = N[0]+M[0]+Q[0]
m.add(538+5*c <= 2*t0+2*M[2]+4*P).only_enforce_if(tight.Not())
m.add(408+5*c <= 2*N[0]+2*M[2]+8*P).only_enforce_if(tight)
m.add(P+32<=2*Q[1])
m.add(E[2]+Q[2]>=13)
qsmall=m.new_bool_var("smallq")
m.add(Q[2]<=2).only_enforce_if(qsmall)
m.add(Q[2]>=3).only_enforce_if(qsmall.Not())
m.add(3*N[2]+M[2]+2*Q[2]>=96).only_enforce_if(qsmall)

d=m.new_int_var(0,32,'d');K=m.new_int_var(0,100,'K')
m.add(d>=c);m.add(K+d>=32);m.add(K<=N[0])
print('params',os.getenv('NEW'),flush=True)
for t,s in enumerate(stages):
    m.add(t0 + M[t] >= 200-s)
    tt=m.new_bool_var(f'tight_s{s}')
    m.add(544 + 5*c <= 2*(t0+M[t]+s)+4*P)
    m.add(546 + 5*c <= 2*(t0+M[t]+s)+4*P).only_enforce_if(tt.Not())
    m.add(416 + 5*c <= 2*(N[0]+M[t]+s)+8*P).only_enforce_if(tt)
    if os.getenv('NEW'):
        m.add(608 + 5*d + 2*K <= 2*(t0+N[0])+4*(M[t]+s)+4*P)
        td=m.new_bool_var(f'tightd_s{s}')
        m.add(544 + 5*d <= 2*(t0+M[t]+s)+4*P)
        m.add(546 + 5*d <= 2*(t0+M[t]+s)+4*P).only_enforce_if(td.Not())
        m.add(416 + 5*d <= 2*(N[0]+M[t]+s)+8*P).only_enforce_if(td)
m.minimize(sum(N+M+Q+E))
sol=cp_model.CpSolver()
sol.parameters.num_workers=1
print(sol.status_name(sol.solve(m)),sol.objective_value)
print('P,c',sol.value(P),sol.value(c))
for s,items in zip(stages,zip(N,M,Q,E)):
    print(s,*[sol.value(x) for x in items])

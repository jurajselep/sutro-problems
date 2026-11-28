from functools import cache
from collections import Counter
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import json,sys,time
from ortools.sat.python import cp_model
W=Path(__file__).resolve().parent
I=(0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)
F=range(1,16)
T=range(16)
def vis(f,t): return (f&t).bit_count()%2
def mask(xs):return sum(1<<f for f in xs)
OUT=(1<<16)-2
VS=[mask(f for f in F if vis(f,t)) for t in T]
FM=[[mask(f for f in F if vis(f,t) and not vis(I[f],l)) for l in T] for t in T]

def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&16:a^=19
    return r
PERMS=[]
for a in F:
    for j in range(4):
        p=[mul(a,f) for f in T]
        for _ in range(j): p=[mul(x,x) for x in p]
        PERMS.append(tuple(p))
@cache
def orbit(H,U):
    return min((mask(p[f] for f in F if H>>f&1),mask(p[f] for f in F if U>>f&1)) for p in PERMS)
@cache
def high_representative(H):return orbit(H,0)[0]
def candidates(groups):
    for p,d,c in groups:
        path=W/f'profiles_{p}_{d}_{c}.txt'
        for ln in path.read_text().splitlines()[:-1]:
            _,_,_,h,u,s,l,n2,more=ln.split(None,8)
            H=int(h)
            if H!=high_representative(H):continue
            for us in combinations([f for f in F if not H>>f&1],int(u)):
                U=mask(us)
                if orbit(H,U)==(H,U):
                    yield p,d,c,H,U,int(s),int(l),int(n2),tuple(json.loads(more))
@cache
def allowed(t,H,U):
    # Dominance is valid since extra failed bits only consume resources.
    ms={m&U for m in FM[t] if m&~(U|H)==0}
    return tuple(m for m in ms if not any(a!=m and a&m==a for a in ms))

def cut(data):
    p,d,c,h,u,spare,l,n2,more=data
    tags=[t for t in T if allowed(t,h,u)]
    branch=2*u.bit_count()+sum((k-2)*u.bit_count() if k!=4 or spare else min(2*u.bit_count(),u.bit_count()+1) for k in more)
    thresholds=[32+2*((h>>f)&1)+((u>>f)&1) for f in F]
    tag_count=[sum(vis(f,t) for t in tags if t) for f in F]
    near_cost={t:min(m.bit_count() for m in allowed(t,h,u)) for t in tags}
    good_count=[sum(vis(f,t) for t in tags if near_cost[t]==0) for f in F]
    cuts={OUT,h,u,h|u,OUT^(h|u),OUT^h}
    for a in (tag_count,good_count):
        for b in set(a):
            cuts.add(mask(f for f in F if a[f-1]<=b))
            cuts.add(mask(f for f in F if a[f-1]==b))
    for f in F: cuts.add(1<<f)
    for cm in cuts:
        if not cm:continue
        total=sum(thresholds[f-1] for f in F if cm>>f&1)
        one,two,three,all_=cut_bounds(cm)
        cap=n2*two+sum(three if k==3 else all_ for k in more)
        for w in (0,1,2,3,4,6,8):
            best=max(((VS[t]&cm).bit_count()-w*near_cost[t] for t in tags),default=-100)
            if total>cap+l*best+w*branch:return False
    return True
@cache
def cut_bounds(m):
    return (max((s&m).bit_count() for s in VS),max(((s|t)&m).bit_count() for s in VS for t in VS),
            m.bit_count()-int(m==OUT),m.bit_count())

@cache
def stars(k):
    def row(ts):
        hits=[sum(vis(f,t) for t in ts) for f in F]
        return ts,mask(f for f,n in zip(F,hits) if n),tuple(max(0,n-2) for n in hits)
    return [row(ts) for ts in combinations_with_replacement(T,k)]
def solve(data,sec=2,paired=True):
    p,d,c,h,u,spare,l,n2,more=data
    M=cp_model.CpModel()
    kinds=[(1,l),(2,n2),*Counter(more).items()]
    av={f:[] for f in F}; fail={f:[] for f in F if u>>f&1}; ab={f:[] for f in fail}
    stubs={t:[] for t in T}; dirty={t:[] for t in T}; interior={t:[] for t in T}
    witness=[]
    loss_charges=[]
    four_vertex_caps=[]
    near_count=u.bit_count()
    for k,n in kinds:
        opts=[]
        if k==1:
            for t in T:
                for fm in allowed(t,h,u):
                    opts.append(((t,),VS[t],(0,)*15,fm))
        else:
            opts=[(ts,active,b,0) for ts,active,b in stars(k)]
        cnt=[]
        for ts,active,b,m in opts:
            if 0 in ts:continue
            ceiling=(0,8,12,14,15)[min(4,k)]
            if ceiling-active.bit_count()>spare:continue
            x=M.new_int_var(0,n,'')
            if k==4:
                loss = 15-active.bit_count()
                loss_charges.append(loss*x)
                four_vertex_caps.append(min(2*near_count, near_count+1+loss,
                                            6*(1+loss))*x)
            for f in F:
                if active>>f&1:av[f].append(x)
                if f in fail:
                    if m>>f&1:fail[f].append(x)
                    if b[f-1]:ab[f].append(b[f-1]*x)
            for t,a in Counter(ts).items():
                stubs[t].append(a*x)
                if k>1:interior[t].append(a*x)
                elif m:dirty[t].append(x)
            cnt.append(x);witness.append((ts,m,x))
        M.add(sum(cnt)==n)
    for f in F:
        level=32+2*((h>>f)&1)+((u>>f)&1)
        v=sum(av[f])
        if h>>f&1:M.add(v>=level)
        else:M.add(v==level)
        if f in fail:M.add(sum(fail[f])<=2+sum(ab[f]))
    supply = 8*l + 12*n2 + sum(14 if k==3 else 15 for k in more)
    M.add(480 + 2*h.bit_count() + near_count + sum(loss_charges) <= supply)
    M.add(sum(x for terms in fail.values() for x in terms) <=
          (2 + sum(k-2 for k in more if k!=4))*near_count + sum(four_vertex_caps))
    if paired:
        edges={t:M.new_int_var(0,p,'') for t in T}
        for t in T:
            M.add(sum(stubs[t])==2*edges[t])
            M.add(sum(dirty[t])<=sum(interior[t]))
        for f in F:M.add(sum(edges[t] for t in T if vis(f,t))>=16)
    solver=cp_model.CpSolver();solver.parameters.num_workers=1;solver.parameters.max_time_in_seconds=sec
    status=solver.solve(M)
    model=[(ts,m,solver.value(x)) for ts,m,x in witness if solver.value(x)>0] if status in (cp_model.OPTIMAL,cp_model.FEASIBLE) else []
    return solver.status_name(status),model

if __name__=='__main__':
    gr=[(int(a),int(b),int(c)) for a,b,c in (fn.stem.split('_')[1:] for fn in W.glob('profiles_*.txt'))]
    pre=Counter();sur=Counter();out=[]
    for v in candidates(gr):
        key=v[:3]+(v[3].bit_count(),v[4].bit_count())
        pre[key]+=1
        if cut(v):sur[key]+=1;out.append(v)
    (W/'cases.json').write_text(json.dumps(out))
    (W/'fast.json').write_text(json.dumps([dict(key=k,before=n,after=sur[k]) for k,n in sorted(pre.items())],indent=2))
    print('fast',sum(pre.values()),sum(sur.values()),sorted(set(v[:3] for v in out)),flush=True)

from inventory import *
from ortools.sat.python import cp_model
from time import monotonic
from math import ceil
import sys
def gf(a,b):
    x=0
    while b:
        if b&1:x^=a
        a=(a<<1)^(19 if a&8 else 0);b>>=1
    return x

def symmetries():
    for sc in F:
        for j in range(4):
            ps={f:gf(sc,f) for f in F}
            for _ in range(j):ps={f:gf(x,x) for f,x in ps.items()}
            def move(m):return sum((m>>f&1)<<ps[f] for f in F)
            if move(H)!=H:continue
            ts={t:next(u for u in F if V[u]==move(V[t])) for t in F}
            ds={l:mask(lambda f:v(l,I[f])) for l in range(16)}
            ls={l:next(k for k in ds if ds[k]==move(ds[l])) for l in ds}
            assert {((ts[t],ls[l])) for t,l in leaf}==set(leaf)
            assert {tuple(sorted(((ts[t],ls[l]),(ts[u],ls[k])))) for (t,l),(u,k) in pairs}==set(pairs)
            yield ts,ls

def solve(sec,threads,checksum=True):
    m=cp_model.CpModel()
    def nat(cap,name):return m.new_int_var(0,cap,name)
    ls={t:nat(W[t]//2,'L'+str(t)) for t in good}
    ys={e:nat(min(W[t] for t in (e[0][0],e[1][0],e[0][0]^e[1][0])),'Y'+str(e)) for e in pairs}
    ns={s:nat(min(W[t] for t in s),'line'+str(s)) for s in lines}
    es={a:nat(W[a[0]]//2,'e'+str(a)) for a in set(leaf)|{x for pr in pairs for x in pr}}
    lineof=lambda t,u:tuple(sorted((t,u,t^u)))
    m.add(sum(ls.values())==30);m.add(sum(ys.values())==21);m.add(sum(es.values())==36)
    for s,n in ns.items():m.add(n==sum(y for (a,b),y in ys.items() if lineof(a[0],b[0])==s))
    for t in F:
        m.add(2*ls.get(t,0)+sum(n for s,n in ns.items() if t in s)==W[t])
        m.add(2*sum(e for a,e in es.items() if a[0]==t)+ls.get(t,0)+sum(y for (a,b),y in ys.items() if a[0]^b[0]==t)==W[t])
    for a,e in es.items():
        inc=[y for pr,y in ys.items() if a in pr]
        m.add(2*e==sum(inc)+(ls.get(a[0],0) if a in leaf else 0))
    for f in F:m.add(sum(e for (t,l),e in es.items() if v(f,t))>=16)
    if checksum:
        for i in (1,2,4,8):
            for j in (1,2,4,8):
                m.add(sum(e for (t,l),e in es.items() if t&i and l&j)==2*nat(18,''))
    # Map the first leaf-count vector to the lexicographically greatest
    # representative of its orbit. The base-five expansion is injective.
    gs=sorted(good);aval=sum(ls[t]*5**i for i,t in enumerate(gs))
    for perm,dm in symmetries():
        m.add(aval>=sum(ls[perm[t]]*5**i for i,t in enumerate(gs)))
    sol=cp_model.CpSolver();sol.parameters.num_workers=threads;sol.parameters.max_time_in_seconds=sec
    st=monotonic();res=sol.solve(m)
    out=dict(status=sol.status_name(res),seconds=round(monotonic()-st,2),workers=threads,checksum=checksum,
             branches=sol.num_branches,conflicts=sol.num_conflicts,stats=sol.response_stats())
    if res in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        out.update(leaves=[[t,n] for t,x in ls.items() if (n:=sol.value(x))],
                   pairs=[[a,b,n] for (a,b),x in ys.items() if (n:=sol.value(x))],
                   edges=[[a,n] for a,x in es.items() if (n:=sol.value(x))])
    return out
if __name__=='__main__':
    out=solve(int(sys.argv[1]),int(sys.argv[2]));(work/'cp.json').write_text(json.dumps(out,indent=1)+'\n');print(out['status'],out['seconds'],out['branches'],flush=True)

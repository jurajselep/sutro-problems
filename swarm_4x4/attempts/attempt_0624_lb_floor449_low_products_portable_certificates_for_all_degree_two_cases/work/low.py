"""Unbranched integer models recovered directly from the fifteen exact occupancies."""
from pathlib import Path
from fractions import Fraction
from collections import defaultdict
import sys,json
work=Path(__file__).resolve().parent
root=work.parents[1]
sys.path.insert(0,str(next(root.glob('attempt_0615*/work'))))
import exact
from strong import Strong
from general import F,V,Q,options
source=next(root.glob('attempt_0601*/work/edges.jsonl'))
def inventory(c):
    p,d,fr,H,N,sp,L,J,more=c
    assert not sp and not more
    O=[0]+[32+2*((H>>f)&1)+((N>>f)&1) for f in F]
    assert sum(O)==8*L+12*J
    return [Fraction(2*sum(O[f] for f in F if V[t]&(1<<f))-sum(O),4) for t in F]

def model(c,W,with_symmetry=False):
    from ortools.sat.python import cp_model
    from itertools import combinations
    P,D,C,h,n,sp,L,J,more=c;W={t:int(v) for t,v in zip(F,W)}
    leaves,pairs=options(h,n);la=set(leaves)|{a for a,b,f in pairs}|{b for a,b,f in pairs}
    m=cp_model.CpModel()
    ls={a:m.new_int_var(0,W[a[0]]//2,'') for a in leaves}
    es={a:m.new_int_var(0,W[a[0]]//2,'') for a in sorted(la)}
    ys={(a,b):m.new_int_var(0,min(W[t] for t in (a[0],b[0],a[0]^b[0])),'') for a,b,f in pairs}
    lines=defaultdict(list);stubs=defaultdict(list);third=defaultdict(list)
    for (a,b),y in ys.items():
        lines[tuple(sorted((a[0],b[0],a[0]^b[0])))].append(y)
        stubs[a].append(y);stubs[b].append(y);third[a[0]^b[0]].append(y)
    ns={line:m.new_int_var(0,min(W[t] for t in line),'') for line in lines}
    m.add(sum(ls.values())==L);m.add(sum(ys.values())==J);m.add(sum(es.values())==P)
    for line,k in ns.items():m.add(k==sum(lines[line]))
    for a,e in es.items():m.add(2*e==ls.get(a,0)+sum(stubs[a]))
    for t in F:
        leaf=sum(v for a,v in ls.items() if a[0]==t)
        m.add(2*leaf+sum(k for line,k in ns.items() if t in line)==W[t])
        m.add(2*sum(e for (u,l),e in es.items() if u==t)+leaf+sum(third[t])==W[t])
    for f in F:
        flag=1<<f;rank=sum(e for (t,l),e in es.items() if V[t]&flag)
        m.add(rank>=16)
        if n&flag:
            fails=sum(z for a,z in ls.items() if (V[a[0]]^Q[a])&flag)+sum(ys[a,b] for a,b,fail in pairs if fail&flag)
            m.add(fails<=2);m.add(rank>=16+fails)
    for i in (1,2,4,8):
        for j in (1,2,4,8):m.add(sum(e for (t,l),e in es.items() if t&i and l&j)==2*m.new_int_var(0,P//2,''))
    if with_symmetry:
        import solve
        assert h==1738 and n==0
        gs=sorted(ls);base=1+max(W[t]//2 for t in F)
        for tmap,lmap in solve.symmetries():
            m.add(sum((ls[(a,b)]-ls[tmap[a],lmap[b]])*base**j for j,(a,b) in enumerate(gs))>=0)
    box=[list(map(int,v.domain)) for v in m.proto.variables]
    rows=[]
    for z in m.proto.constraints:
        assert z.has_linear()
        lo,hi=z.linear.domain
        rows.append([lo if lo>-2**60 else None,hi if hi<2**60 else None,dict(zip(z.linear.vars,z.linear.coeffs))])
    roles={name:[z.index for z in vv.values()] for name,vv in [('L',ls),('N',ns),('E',es),('Y',ys)]}
    return rows,box,roles

def main(limit):
    for obj in map(json.loads,source.read_text().splitlines()):
        c=obj['case'];W=inventory(c);out=dict(case=c)
        if any(x.denominator!=1 for x in W):
            t=next(i for i,x in enumerate(W,1) if x.denominator!=1);out.update(tag=t,value=str(W[t-1]))
        else:
            rows,box,roles=model(c,W);solver=Strong(rows,box,roles);cert=solver.node(limit)
            out.update(nodes=solver.nodes,proof=cert)
            if cert:exact.verify(rows,box,cert)
        print(c[:5],bool(out.get('tag') or out.get('proof')),out.get('nodes'),flush=True)
        with (work/f'low-{limit}.jsonl').open('a') as fh:fh.write(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(int(sys.argv[1]))

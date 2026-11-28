"""Lift each frozen cap-447 row to explicit (N,M,Q,E) at thresholds 9,16,25."""
import json
from collections import Counter
from importlib.util import spec_from_file_location,module_from_spec
from subprocess import check_output
from cuts import swarm,work
src=next(swarm.glob('attempts/attempt_0140*/work/probe447.py'));spec=spec_from_file_location('previous',src)
mod=module_from_spec(spec);spec.loader.exec_module(mod)

def lower(c,p,broad):
    return max(120+c+(c+3)//4,121 if p<40 else 120,122+c+c//4 if 4*p<152+3*c+(c+3)//4 or broad and p<=38 else 0)
def permitted_b(row,b,h):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d=row
    return (2*h<=n0+b+32+2*d+4*p and h<=b+n1+d+2*p
            and 32+2*h<=c+2*(b+n0+d)+4*p and 96+2*h<=c+t0+n0+2*b+2*p
            and 64+2*h<=t0+b+32+2*p
            and (64+2*h<t0+b+32+2*p or 2*h<=n0+b+32+4*p))
def lift(row,h):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d=row
    tiers=[(4,n4,m4,q4,e4)]
    for s,r in [(9,r9),(16,r16),(25,r25)]:
        nexts=[]
        for old,nmax,mmax,qmax,emax,*rest in tiers:
            for m in range(mmax+1):
                if not permitted_b(row,s+m,h):continue
                for e in range(max(0,16-s,emax-(s-old)),emax+1):
                    for q in range(qmax+1):
                        n=r-m-e-q
                        if n<max(0,32-s-c,16 if s==16 else 7 if s==25 else 0) or n>nmax:continue
                        if s<17 and e+q<17-s:continue
                        nexts.append((s,n,m,q,e,(old,nmax,mmax,qmax,emax),*rest))
        tiers=nexts
    assert all(len(t)==8 for t in tiers)
    return tiers
raw=check_output([mod.scanner,'joint-reserve','cases','447','--strict-incidence'])
for broad in (False,True):
    rows=[]
    for line in raw.splitlines():
        row=list(map(int,line.split()));c,p=row[0],row[7];h=lower(c,p,broad)
        hs,zs=mod.limits(row)
        if h>min(hs.values()) or 32-c+2*h>min(zs.values()):continue
        lifted=lift(row,h)
        def dat(t,s):
            site=next(v for v in [t[:5],*t[5:]] if v[0]==s)
            return site[1:]
        costs=lambda t,s:sum(dat(t,s)[1:])
        vals=[costs(t,16) for t in lifted]
        res={'row':row,'lifts':len(lifted),'res16_values':sorted(set(vals)),
             'res25_values':sorted({costs(t,25) for t in lifted}),
             'example':None if not lifted else [dat(lifted[0],s) for s in (9,16,25)]}
        rows.append(res)
    print('broad',broad,'rows',len(rows),'feasible',sum(r['lifts']>0 for r in rows),'res16',Counter((r['row'][0],tuple(r['res16_values'])) for r in rows),'res25',Counter(tuple(r['res25_values']) for r in rows))
    (work/f'residue_{int(broad)}.json').write_text(json.dumps(rows,indent=2)+'\n')

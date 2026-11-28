from lp import *
from fractions import Fraction
from collections import Counter
from pathlib import Path
import json

def lines(name): return [json.loads(row) for row in (W/name).read_text().splitlines()]
def key(v):return tuple(v[:8])+tuple(v[8])
def symmetry():
    assert len(set(PERMS))==60
    for p in PERMS:
        perm=lambda m:mask(p[f] for f in F if m>>f&1)
        for t in T:
            t2=VS.index(perm(VS[t]))
            assert sorted(perm(m) for m in FM[t])==sorted(FM[t2])
def local_check(v,sol):
    p,d,c,H,U,spare,L,n2,more=v
    deg=Counter();tally=Counter();fail=Counter();branches=Counter();inside=Counter();dirty=Counter();seen=Counter()
    for ts,m,n in sol:
        assert n>0
        deg[len(ts)]+=n
        if len(ts)==1: assert m in allowed(ts[0],H,U)
        for t in ts:
            tally[t]+=n
            if len(ts)>1:inside[t]+=n
            elif m:dirty[t]+=n
        for f in F:
            k=sum(vis(f,t) for t in ts)
            seen[f]+=n*(k>0);branches[f]+=n*max(k-2,0);fail[f]+=n*((m>>f)&1)
    assert deg==Counter([1]*L+[2]*n2+more)
    assert sum(deg.values())==d and sum(tally.values())==2*p
    for t in T:assert tally[t]%2==0 and dirty[t]<=inside[t]
    for f in F:
        assert sum(tally[t]//2 for t in T if vis(f,t))>=16
        if H>>f&1:assert seen[f]>=34
        elif U>>f&1:assert seen[f]==33 and fail[f]<=2+branches[f]
        else:assert seen[f]==32 and fail[f]==0
    return dict(active=dict(seen),edges={t:k//2 for t,k in sorted(tally.items())})

def replay():
    symmetry()
    rows=[(36,51,0,2),(36,52,1,2),(37,48,0,9),(38,46,0,1),(38,47,1,3),(39,43,0,1),(40,44,2,3)]
    cs=list(candidates([r[:3] for r in rows]));kept={key(v) for v in cs if cut(v)}
    lp=lines('lp.jsonl');integer=lines('integer.jsonl');paired=lines('paired.jsonl');opt=lines('coset.jsonl')
    assert {key(v['case']) for v in lp}==kept
    for item in lp:
        if not item['certificate']:continue
        cert=item['certificate'];a,b,n=matrices(item['case']); y=np.array([cert['terms'].get(k,0) for k in n],dtype=object)
        assert all(y>=0) and all(y@a>=0) and y@b==cert['contradiction']<0
    assert {key(v['case']) for v in integer}=={key(v['case']) for v in lp if not v['certificate']}
    assert all(v['status'] in ('INFEASIBLE','OPTIMAL') for v in integer+paired)
    assert {key(v['case']) for v in paired}=={key(v['case']) for v in integer if v['status']=='OPTIMAL'}
    actual=[q for q in paired if q['status']=='OPTIMAL']
    cosets=[]
    for q in actual:
        p,d,c,H,U,spare,L,n2,more=q['case']; assert U==spare==0
        checks=local_check(q['case'],q['witness'])
        caps=[];allowed_tags={}
        for t in F:
            fm=[m for m in FM[t] if not(m&~H)]
            if not fm:continue
            R=32-2*(H.bit_count()-2*(VS[t]&H).bit_count())-more.count(4)
            assert R%4==0
            leafmax=R//8;failmax=max(m.bit_count() for m in fm)
            caps += [failmax]*leafmax;allowed_tags[t]=[leafmax,failmax]
        ub=sum(sorted(caps,reverse=True)[:L])
        if p==38:(W/'positive_38_46.json').write_text(json.dumps(dict(case=q['case'],witness=q['witness'],checks=checks),indent=2)+'\n')
        minGL=4608
        assert 1344*ub<L*minGL
        cosets.append(dict(p=p,d=d,c=c,H=H,U=U,L=L,tag_caps=allowed_tags,per_coset_upper=ub,
                           gl_lower_on_full_tag_rank_one=L*minGL,pencils_times_upper=1344*ub))
    counts={i:sum(r[3] for r in rows if r[:3] in {tuple(v['case'][:3]) for v in actual}) for i in ['local_rows']}
    counts.update(physical_groups=7,prior_rows=21,orbit_cases=len(cs),after_fast=len(kept),after_rational= len(integer),
                  after_integer=len(paired),after_paired=len(actual),cross_pencil_survivors=0)
    out=dict(stages=counts,cosets=cosets,field_changes=60,rank_one_full_tag_min=4608,
             full_rank_matrices=20160,pencil_cosets=1344,conditional_on='All-pencil physical transfer and certified global rank counts of attempt 198.')
    (W/'summary.json').write_text(json.dumps(out,indent=2)+'\n')
    print(counts)
if __name__=='__main__':replay()

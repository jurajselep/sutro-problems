"""Combine exact box propagation with parity consequences of all equalities."""
from pathlib import Path
import gzip,json,sys,time
from collections import Counter
w=Path(__file__).resolve().parent
attempts=w.parents[1]
sys.path.insert(0,str(next(attempts.glob('attempt_0624*/work'))))
from low import inventory,model

def ceildiv(a,b):return -((-a)//b)
def propagate(rows,bounds,export=False):
    size=len(bounds);offset=[0]*size;step=[1]*size
    box=[list(interval) for interval in bounds]; stats=Counter()
    for iteration in range(250):
        changed=False;eqs=[]
        for idx,(low,high,terms) in enumerate(rows):
            const=sum(a*offset[j] for j,a in terms)
            coeff=[(j,a*step[j]) for j,a in terms]
            lo=None if low is None else low-const
            hi=None if high is None else high-const
            mini=sum(a*box[j][int(a<0)] for j,a in coeff)
            maxi=sum(a*box[j][int(a>0)] for j,a in coeff)
            if (lo is not None and maxi<lo) or (hi is not None and mini>hi):
                return dict(outcome='excluded',reason='row interval',rounds=iteration+1,**stats)
            changes=[]
            for j,a in coeff:
                lower,upper=box[j]
                other_min=mini-a*box[j][int(a<0)]
                other_max=maxi-a*box[j][int(a>0)]
                if a>0:
                    if lo is not None:lower=max(lower,ceildiv(lo-other_max,a))
                    if hi is not None:upper=min(upper,(hi-other_min)//a)
                else:
                    if hi is not None:lower=max(lower,ceildiv(hi-other_min,a))
                    if lo is not None:upper=min(upper,(lo-other_max)//a)
                if lower>upper:return dict(outcome='excluded',reason='empty box',rounds=iteration+1,**stats)
                if [lower,upper]!=box[j]:changes.append((j,lower,upper))
            for j,l,h in changes:box[j]=[l,h];stats['tightenings']+=1;changed=True
            if lo is not None and lo==hi:
                eqs.append((sum(1<<j for j,a in coeff if a%2),lo%2))
        for j,(low,high) in enumerate(box):
            if low==high:eqs.append((1<<j,low%2))
        basis={}
        for bits,parity in eqs:
            while bits:
                k=bits.bit_length()-1
                if k not in basis: basis[k]=(bits,parity);break
                other,rhs=basis[k];bits^=other;parity^=rhs
            else:
                if parity:return dict(outcome='excluded',reason='modular inconsistency',rounds=iteration+1,**stats)
        # Express each pivot in free variables. A pivot independent of every free variable is fixed mod 2.
        pivots=0
        for j in sorted(basis):
            bits,r=basis[j];others=bits&pivots
            while others:
                k=others.bit_length()-1;sub,v=basis[k];bits^=sub;r^=v;others=bits&pivots
            basis[j]=(bits,r);pivots|=1<<j
            low,high=box[j]
            if bits==(1<<j) and low<high:
                low=ceildiv(low-r,2);high=(high-r)//2
                if low>high:return dict(outcome='excluded',reason='parity incompatible with box',rounds=iteration+1,**stats)
                box[j]=[low,high];offset[j]+=step[j]*r;step[j]*=2;changed=True;stats['parity_substitutions']+=1
        if not changed:
            if export:
                reduced=[]
                for lo,hi,terms in rows:
                    const=sum(a*offset[j] for j,a in terms)
                    reduced.append((None if lo is None else lo-const,None if hi is None else hi-const,
                                    {j:a*step[j] for j,a in terms}))
                return reduced,box,dict(offset=offset,step=step)
            return dict(outcome='survives',rounds=iteration+1,**stats)
    raise RuntimeError('propagation did not converge')
def sparse(rows):
    return [(lo,hi,[(int(j),int(a)) for j,a in dict(coeff).items() if a]) for lo,hi,coeff in rows]
if __name__=='__main__':
    assert propagate(sparse([(1,1,[(0,2)])]),[(0,2)])['outcome']=='excluded'
    assert propagate(sparse([(2,2,[(0,1),(1,2)])]),[(0,2),(0,2)])['outcome']=='survives'
    with gzip.open(next(attempts.glob('attempt_0615*/work/integer-models.jsonl.gz')),'rt') as src:records=list(map(json.loads,src))
    for line in next(attempts.glob('attempt_0624*/work/low-45.jsonl')).read_text().splitlines():
        c=json.loads(line)['case'];W=inventory(c)
        if any(x.denominator!=1 for x in W):continue
        rows,box,_=model(c,W);records.append(dict(case=c,bounds=box,rows=rows))
    ts=time.perf_counter();out=[]
    for r in records:
        result=propagate(sparse(r['rows']),r['bounds'])
        out.append(dict(case=r['case'],**result))
    elapsed=time.perf_counter()-ts
    (w/'propagation.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in out))
    print(json.dumps(dict(profiles=len(out),excluded=sum(r['outcome']=='excluded' for r in out),seconds=elapsed,
                          profiles_per_second=len(out)/elapsed,hard=[r for r in out if r['case'][:4]==[36,51,0,1738]])),flush=True)

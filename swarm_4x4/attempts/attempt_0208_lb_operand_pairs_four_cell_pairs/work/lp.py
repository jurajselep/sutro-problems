"""Generate exact rational LP branch certificates. Lean checks all integer consequences."""
from fractions import Fraction
from functools import reduce
from itertools import product
from math import lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

names="c n0 n1 n4 m4 q4 t0 p q1 e4 r9 d dd g".split()
N=len(names)
class E(tuple):
    def __add__(s,t):
        if isinstance(t,int):t=constant(t)
        return E(x+y for x,y in zip(s,t))
    def __radd__(s,t):return s+t
    def __neg__(s):return E(-x for x in s)
    def __sub__(s,t):return s + -t
    def __rsub__(s,t):return -s+t
    def __mul__(s,v):return E(x*v for x in s)
    __rmul__=__mul__
def constant(x):return E([0]*N+[x])
variables=[E([int(i==j) for i in range(N)]+[0]) for j in range(N)]
c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,d,dd,g=variables
base=dict(
hc0=c+n0-32,hc1=c+n1-31,hc4=c+n4-28,
ht=t0-n0-2*p-64,hcheap=2*t0+2*m4+4*p-536-5*c,
hpaired=4*(n1+m4+q1)+6*p-528-5*c,
hcut3=3*n4+m4+3*q4-93,he=e4-12,hspill=e4+q4-13,
hmix=t0+m4-196,hr9=r9-34,
hcopy4=2*t0+2*n0+4*m4+4*p-656-3*c,
hcopy9=2*t0+2*n0+4*r9+c+4*p-760,
hreserve0=t0-n0-3*p-32-d,hreserve1=2*q1-p-32-2*d,
hdual=4*(n0+m4+36)+16*p+8*d-960-10*c,
hpair9=4*(r9+n1+d)+8*p-568-c,
hhall=2*(m4+n0+d)+4*p-264,hhall9=2*(r9+c+n0+d)+4*p-316,
hcap=382-t0-n1-p-q1-n4-m4-q4-e4-r9,hinc=4*dd+8*p-480-5*c,
hfour=4+m4+n1+d-dd,hnine=r9+c+n1+d-dd-22,
hcomb4=n0+m4+36+2*d-2*dd,hcomb9=n0+r9+c+10+2*d-2*dd,
hhall4r=c+2*(4+m4+n0+d)+4*p-32-2*(120+c+g),
hhall9r=c+2*(r9+c+n0+d)+4*p-76-2*(120+c+g),
hgl=4*g-c,hgu=c+3-4*g)
base.update({'z'+n:v for n,v in zip(names,variables)})
qoptions=[{'hqa':-q4+i,'hqb':q4-i,'hqov':3*n4+m4+max(0,i-1)*2+i-96,
           'hqfinal':n4+m4-[43,42,39][i]} for i in range(3)]+[{'hqa':q4-3}]
charges=[2*t0+2*m4+4*p-538-5*c,2*n0+2*m4+8*p-408-5*c]
charges9=[2*t0+2*r9+4*p-590-3*c,2*t0+2*r9+2*p-524-3*c]
outcomes=[{'hpbad':34-p},{'hpbad':p-37},{'hpbad':35-p,'hdbad':49-dd},
 {'hpbad':35-p,'hdbad':dd-51},{'hpbad':p-36,'hdbad':47-dd},{'hpbad':p-36,'hdbad':dd-49}]
# For the last four cases, force exactly 35/36: otherwise they overlap a valid pair.
for i,op in enumerate(outcomes[2:]):
    op['hpexact']=p-35 if i<2 else 36-p

def expr(row):
    terms=[]
    for v,x in zip(names+[''],row):
        if x==0:continue
        atom=v if abs(x)==1 and v else str(abs(x)) + (('*'+v) if v else '')
        terms.append(('+' if x>0 else '-')+atom)
    return ''.join(terms).lstrip('+') or '0'
def subset_certificate(rows):
    M=np.array(list(rows.values()))
    # Farkas feasible iff r>=0 force an integer-negative constant.
    cols=np.c_[M[:,:N],M[:,N]].T
    r=linprog(np.ones(len(M)),A_eq=cols,b_eq=[0]*N+[-1],bounds=(0,None),method='highs')
    assert r.success,r.message
    fs=[Fraction(float(x)).limit_denominator(1000000) for x in r.x]
    d=reduce(lcm,(x.denominator for x in fs),1)
    co=[int(x*d) for x in fs]
    terms=[(n,m) for n,m in zip(rows,co) if m]
    result=sum((rows[k]*v for k,v in terms),constant(0))
    assert all(x==0 for x in result[:-1]) and result[-1]<0,(terms,result)
    return terms
def cert_term(terms):
    if len(terms)>1:
        mid=len(terms)//2
        return '(Int.add_nonneg '+cert_term(terms[:mid])+' '+cert_term(terms[mid:])+')'
    k,v=terms[0]
    return k if v==1 else f'(Int.mul_nonneg (show (0:Int) ≤ {v} by decide) {k})'
def gen(rows,out,depth=0):
    global nodes
    nodes+=1
    M=np.array(list(rows.values()))
    r=linprog(np.zeros(N),A_ub=-M[:,:N],b_ub=M[:,N],bounds=(None,None),method='highs')
    space='  '*depth
    if r.status==2:
        terms=subset_certificate(rows)
        out.extend([space+'have neg := '+cert_term(terms), space+'omega'])
        return
    assert r.success,r.message
    fracs=[abs(x-round(x)) for x in r.x]
    assert max(fracs)>1e-5,r.x
    # Branch on D, c and P before the nuisance counters while they are fractional.
    j=next((i for i in [7,0,12,5,13,4,2,3,6,1,8,9,10,11] if fracs[i]>1e-5),None)
    x=int(np.floor(r.x[j]))
    var=variables[j];name=f'b{depth}'
    out.append(space+f'by_cases h : {names[j]} ≤ {x}')
    for side,e in [(True,x-var),(False,var-x-1)]:
        out.append(space+f'· have {name} : 0 ≤ {expr(e)} := by omega')
        gen(rows|{name:e},out,depth+1)

if __name__=='__main__':
    root=Path('candidate/lean/Matmul4x4/Proofs')
    header='import Matmul4x4.Proofs.TwoFinalCuts\n\nset_option linter.unusedVariables false\nnamespace Matmul4x4.Proofs.PairIntegration.Numeric\n\n'
    heads=[];counts=[]
    for iq,qo in enumerate(qoptions):
      blocks=[]
      for ic,ic9,io in product(range(2),range(2),range(len(outcomes))):
        extra=qo|{'hch':charges[ic],'hch9':charges9[ic9]}|outcomes[io]
        rows=base|extra
        out=[];nodes=0
        gen(rows,out)
        used={k:v for k,v in rows.items() if any(k in line.replace('(',' ').replace(')',' ').split() for line in out)}
        name='branch_'+''.join(map(str,[iq,ic,ic9,io]))
        bind=' '.join(f'({k} : 0 ≤ {expr(v)})' for k,v in used.items())
        counts.append(nodes)
        blocks.append(f'private theorem {name} ({" ".join(names)} : Int)\n    {bind} : False := by\n  '+'\n  '.join(out).replace('\n  \n','\n')+'\n')
        heads.append((name,list(used)))
      (root/f'PairBranch{iq}.lean').write_text(header+'\n'.join(blocks).replace('private theorem branch_', 'theorem branch_')+'\nend Matmul4x4.Proofs.PairIntegration.Numeric\n')
    import json
    Path('work/branches.json').write_text(json.dumps(heads))
    print('nodes',sum(counts),'max tree',max(counts),'branches',len(heads))

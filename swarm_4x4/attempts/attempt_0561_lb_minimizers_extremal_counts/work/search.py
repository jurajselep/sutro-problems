from itertools import combinations, product
import json
from math import gcd

import numpy as np
from z3 import *

from probe import *

add('reserve0', n0+3*p+d+32, t)
add('reserve1', p+2*d+32, 2*q1)
add('touch1', 31, c+n1)
add('touch4', 28, c+n4)
add('paired4', H, 4+m+n1+d+2*p)
add('cover4', D, 4+m+n1+d)
add('coverIncidence', H, D+2*p)
add('cut3', 93, 3*n4+m+3*q)
add('mixing4', 200, t+m+4)
add('cutwidth16',20,r16)
add('rankLoss25',10,r25)
add('rankLoss16',19,r16)
add('creation4',2*H+28,t+m+2*p)
add('hall4',32+2*H,c+2*(4+m+n0+d)+4*p)
add('creationHall4',96+2*H,c+t+n0+2*(m+4)+2*p)
add('combined4',2*H,n0+m+36+2*d+4*p)
add('exitspill4',13,q+e)
add('exit4',12,e)
add('quad4',0,q)

# Column order: archived integer counters, additional visible integer counters, hidden tier counters, constant.
visible = prior['counter_vars'] + (D,H)
hidden = (*ns.values(),*ms.values(),*qs.values(),*es.values())
vs = (*visible,*hidden)
origin = [(v, IntVal(0)) for v in vs]
def vector(expr):
    k = simplify(substitute(expr,*origin)).as_long()
    a = [simplify(substitute(expr,*(origin[:i]+[(v,IntVal(1))]+origin[i+1:]))).as_long()-k
         for i,v in enumerate(vs)]
    assert is_true(simplify(expr == Sum(*(a_i*v for a_i,v in zip(a,vs)),k),som=True))
    return (*a,k)

names = list(rows)
matrix = np.array([vector(e) for e,_ in rows.values()],dtype=np.int64)
archive = []
raw_file = next(ATTEMPTS.glob('attempt_0237_*/work/frontier448.txt'))
for line in raw_file.read_text().splitlines():
    head,tail = line.split('|')
    i,vertex,*_ = map(int,head.split())
    vals=tuple(map(int,tail.split()))
    c0, p0 = vals[0], vals[7]
    strict = max(120 + c0 + (c0 + 3)//4, 121 if p0 < 40 else 120)
    floor = 122 + c0 + c0//4 if p0 <= 38 or 4*p0 < 152 + 3*c0 + (c0+3)//4 else 0
    archive.append((i, vals + (vertex, max(strict, floor))))
archmat=np.array([vals for _,vals in archive],dtype=np.int64)
v=len(visible)

# Enumerate distinct supports of size <=3 and coefficients below the denominator.
# Ceil each coefficient since all counters are nonnegative, then ceil the RHS.
# Keep only cuts that project out all 12 hidden variables and remove an archived row.
def search():
    best = {}
    attempted = 0
    projected = set()
    genuinely_rounded = set()
    for k in range(1,4):
        supports = np.array(list(combinations(range(len(names)),k)))
        selected = matrix[supports]
        for den in range(2,5):
            for weights in product(range(1,den),repeat=k):
                if gcd(den,*weights)>1:
                    continue
                coefs = np.einsum('ijk,j->ik',selected,weights)
                attempted += len(supports)
                # All hidden coefficients ceil to 0.
                keep=(coefs[:,v:-1] <= 0).all(axis=1) & (coefs[:,v:-1] > -den).all(axis=1)
                ints = -((-coefs[keep,:v])//den)
                bs = (-coefs[keep,-1]+den-1)//den
                projecteds = np.column_stack((ints,bs))
                projected.update(map(tuple,projecteds.tolist()))
                # A fractional RHS is precisely where the ceiling strengthens the
                # resulting inequality after coefficient rounding.
                frac = bs*den > -coefs[keep,-1]
                genuinely_rounded.update(map(tuple,projecteds[frac].tolist()))
                lhs=ints@archmat.T
                cuts=(lhs < bs[:,None])
                for j in np.flatnonzero(cuts.any(axis=1)):
                    rounded=tuple(map(int,projecteds[j]))
                    support=supports[keep][j]
                    agg=coefs[keep][j]
                    key=rounded
                    if key in best:
                        continue
                    best[key]=dict(terms={names[i]:w for i,w in zip(support,weights)}, divisor=den,
                                   vector=list(map(int,agg)), coefficients=list(rounded[:-1]), rhs=rounded[-1],
                                   excluded=[archive[i][0] for i in np.flatnonzero(cuts[j])],
                                   rhs_rounded=bool(frac[j]))
    return best,attempted,len(projected),len(genuinely_rounded)

def check_saved(cuts):
    for cut in cuts:
        total=sum(w*matrix[names.index(n)] for n,w in cut['terms'].items())
        assert np.array_equal(total, cut['vector'])
        den=cut['divisor']
        round_coefs=-(-total[:-1]//den)
        assert round_coefs[v:].tolist()==[0]*len(hidden)
        assert round_coefs[:v].tolist()==cut['coefficients']
        assert (-total[-1]+den-1)//den==cut['rhs']
    for cap in (447,448):
        for prof in prior['profiles']:
            for full in (False,True):
                s=solver(prof,cap,full)
                s.add(H==122,g==0,*(Sum([a*x for a,x in zip(cut['coefficients'],visible) if a])>=cut['rhs'] for cut in cuts))
                result=s.check()
                assert result in (unsat,sat)
                print('minimum check',cap,prof,'raw' if full else 'projected',result,flush=True)

if __name__=='__main__':
    cuts,attempted,projected,rounded=search()
    witnesses=sorted(cuts.values(),key=lambda x:(-len(x['excluded']),len(x['terms']),x['divisor'],list(x['terms'])))
    pth=WORK/'certificates.json'
    pth.write_text(json.dumps(dict(visible=list(map(str,visible)),hidden=list(map(str,hidden)),tested=attempted,
                                  projected=projected,fractional_rhs=rounded,cuts=witnesses),indent=2)+'\n')
    print('combinations',attempted,'projected cuts',projected,'fractional rhs',rounded,'separators',len(witnesses),flush=True)
    print('excluded',sorted({i for cut in witnesses for i in cut['excluded']}),flush=True)
    for cut in witnesses[:10]:
        print(cut,flush=True)
    check_saved(witnesses)

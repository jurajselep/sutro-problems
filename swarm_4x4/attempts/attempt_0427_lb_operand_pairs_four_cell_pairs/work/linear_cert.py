"""Produce simple Farkas certificates for the sparse cap contradiction."""
import itertools

import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm, gcd
from functools import reduce

# Affine inequalities are stored as nonnegative expressions.
variables = "c n0 n1 n4 m q t p q1 e r d H g D".split()
unit = np.eye(len(variables)+1,dtype=np.int64)
c,n0,n1,n4,m,q,t,p,q1,e,r,d,H,g,D,one=unit
base = dict(hc1=c+n1-31*one,hc4=c+n4-28*one,he=e-12*one,hspill=q+e-13*one,
    reserve0=t-n0-3*p-d-32*one,reserve1=2*q1-p-2*d-32*one,
    cap=387*one-n1-n4-m-q-t-p-q1-e-r,hg=4*g-c,hi=H-c-g-120*one,
    hall9=3*c+2*n0+4*p+2*r+2*d-2*H-76*one, physical=2*p+D-H,
    vertices9=c+n1+r+d-D-22*one,component=30*(4*one+m+n0+d)+26*p-1920*one-22*D)
remaining = [dict(hmass=n4+m-43*one,hq0=-q),dict(hmass=n4+m-42*one,hq0=one-q,hq1=q-one),
    dict(hmass=n4+m-39*one,hq0=2*one-q,hq1=q-2*one),dict(hq0=q-3*one)]
creation = [dict(hcreation=m+t+2*p-2*H-29*one),dict(hcreation=n0+m+4*p+36*one-2*H)]
surplus = [dict(hthreshold=4*p-3*c-g-152*one,hprod=p-39*one),
    dict(hsurplus=4*H-5*c-485*one)]


def cert(rows):
    keys = [*rows, *variables]
    ar = np.array([*rows.values(), *unit[:-1]])
    mat = ar.T
    wanted = np.zeros(mat.shape[0])
    wanted[-1] = -1
    result = linprog(np.ones(len(keys)), A_eq=mat, b_eq=wanted, bounds=(0,None),method="highs")
    if not result.success:
        return None
    frac = [Fraction(float(x)).limit_denominator(100000) for x in result.x]
    factor = lcm(*(x.denominator for x in frac))
    mult = [int(x*factor) for x in frac]
    assert np.array_equal(mat@mult, wanted*factor)
    g = reduce(gcd,mult)
    return [(key,factor//g) for key,factor in zip(keys,mult) if factor]


def primal(rows):
    ar=np.array(list(rows.values()))
    return linprog(np.ones(len(variables)), A_ub=-ar[:,:-1], b_ub=ar[:,-1],
                 bounds=(0,None),method="highs")


if __name__ == '__main__':
    for digits in itertools.product(range(4),range(2),range(2)):
        a,b,f=digits
        rows=base | remaining[a] | creation[b] | surplus[f]
        certificate=cert(rows)
        print(digits, certificate if certificate else dict(zip(variables,primal(rows).x)))


def tree(rows, depth=0):
    if proof := cert(rows):
        return ('leaf', proof, rows)
    assert depth < 24
    lp = primal(rows)
    assert lp.success
    candidates = sorted((min(value%1, 1-value%1),i,value) for i,value in enumerate(lp.x)
                        if abs(value-round(value)) > 1e-7)
    assert candidates, lp.x
    # This order prioritizes small counters shared by multiple inequalities.
    priority = ['c','g','p','q','d','D','H']
    _, i, v = min(candidates, key=lambda it:
                  priority.index(variables[it[1]]) if variables[it[1]] in priority else 100-it[0])
    k = int(np.floor(v))
    lo,hi=f'hlo{depth}',f'hhi{depth}'
    return ('branch',variables[i],k,lo,hi,
            tree(rows|{lo:k*one-unit[i]},depth+1),
            tree(rows|{hi:unit[i]-(k+1)*one},depth+1))


def summary(tree):
    return 1 if tree[0]=='leaf' else summary(tree[-2])+summary(tree[-1])

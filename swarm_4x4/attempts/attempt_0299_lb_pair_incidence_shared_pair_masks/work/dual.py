from probe import *
from scipy.optimize import linprog
import numpy as np
from fractions import Fraction
from math import lcm, gcd
from functools import reduce
chars=[1<<f for f in F]
pair=sorted({a|b for a in seen for b in seen})
def dot(a,q):
    return sum(x for i,x in enumerate(q,1) if a>>i&1)
def row(a):
    return [int(bool(a&b)) for b in chars]
remain=json.loads((w/'binary.json').read_text())['remaining']
records={}
for h in remain:
    eligible=compatible[h]
    rows=np.array([row(seen[t])+[-1,0,0] for t in eligible]+[row(a)+[0,-1,0] for a in seen]+[row(a)+[0,0,-1] for a in pair])
    obj=np.array([-(31+2*bool(h&b)) for b in chars]+[30,4,17])
    res=linprog(obj,A_ub=rows,b_ub=np.zeros(len(rows)),bounds=[(0,1)]*15+[(None,None)]*3)
    if not res.success: raise Exception(res)
    if res.fun>=-1e-8: continue
    fr=[Fraction(float(x)).limit_denominator(1000) for x in res.x[:15]]
    d=lcm(*(x.denominator for x in fr))
    q=[int(x*d) for x in fr]
    defcert=sum((31+2*bool(h&b))*x for b,x in zip(chars,q))-30*max(dot(seen[t],q) for t in eligible)-4*max(dot(a,q) for a in seen)-17*max(dot(a,q) for a in pair)
    assert defcert>0
    records[h]=q
print('weighted positive solved',len(records),'of',len(remain),'max weight',max(max(q) for q in records.values()))
(w/'weighted.json').write_text(json.dumps(records))

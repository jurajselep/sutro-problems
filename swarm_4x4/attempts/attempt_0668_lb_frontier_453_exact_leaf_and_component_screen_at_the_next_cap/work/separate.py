from code_bounds import local,w
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
import numpy as np,json
def separate(p,d,K,F):
    slack=2*p-32-4*K+F
    assert slack<3  # Every nonempty auxiliary component would need at least dimension plus three.
    types=[(s,n,local(s,n,True)) for s in range(1,33-2*(K-1)+F) for n in range(s+4-int(s==1),s+4-int(s==1)+slack+1) if local(s,n,True)<100]
    rows=np.array([[s,1,-int(s==1),-n] for s,n,u in types]);obj=np.array([u for s,n,u in types]);target=np.array([32,K,-F,-2*p])
    # Optimize a linear inequality valid for every local type. The dimension coefficient is free.
    r=linprog(-target,A_ub=rows,b_ub=obj,bounds=[(None,None),(0,None),(0,None),(0,None)],method='highs')
    assert r.success
    weights=[Fraction(float(x)).limit_denominator(100) for x in r.x];den=lcm(*(f.denominator for f in weights));nums=[int(x*den) for x in weights]
    assert all(np.dot(row,nums)<=den*u for row,u in zip(rows,obj))
    result=int(np.dot(target,nums))
    return dict(products=p,directions=d,kept=K,singletons=F,spare=slack,local_types=types,weights=nums,denominator=den,global_numerator=result,excludes=result>d*den)
out=[separate(*q) for q in [(38,46,11,0),(39,46,12,2),(40,44,12,2)]]
(w/'linear-cuts.json').write_text(json.dumps(out)+'\n')
print([(r['weights'],r['denominator'],r['global_numerator'],r['excludes']) for r in out])

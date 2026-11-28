from separate import *
from math import floor
def prove(case):
    entries=case['local_types'];p=case['products'];d=case['directions'];K=case['kept'];F=case['singletons']
    A=np.array([[s,1,-int(s==1),-n] for s,n,u in entries],dtype=int).T
    U=np.array([u for s,n,u in entries]);B=np.array([32,K,-F,-2*p]);flags=list(range(len(entries)))
    def tree(A,B,restr):
        res=linprog(U,A_eq=A[:1],b_eq=B[:1],A_ub=-A[1:],b_ub=-B[1:],bounds=(0,None),method='highs')
        # Look directly for nonnegative rational weights proving at least d+epsilon, including infeasible branches.
        cut=linprog([0]*len(B),A_ub=np.vstack([A.T,-B]),b_ub=np.append(U,-(d+0.001)),bounds=[(None,None)]+[(0,None)]*(len(B)-1),method='highs')
        if cut.success:
            weights=[Fraction(float(x)).limit_denominator(100000) for x in cut.x]
            den=lcm(*(f.denominator for f in weights));nums=[int(x*den) for x in weights]
            assert all(sum(int(a)*z for a,z in zip(col,nums))<=den*u for col,u in zip(A.T,U))
            assert sum(int(a)*z for a,z in zip(B,nums))>den*d
            # Prefer short simple optimal multipliers for feasible nodes.
            if res.success:
                dual=linprog(-B,A_ub=A.T,b_ub=U,bounds=[(None,None)]+[(0,None)]*(len(B)-1),method='highs')
                if dual.success:
                    fs=[Fraction(float(x)).limit_denominator(1000) for x in dual.x];dd=lcm(*(f.denominator for f in fs));nn=[int(x*dd) for x in fs]
                    if all(sum(int(a)*z for a,z in zip(col,nn))<=dd*u for col,u in zip(A.T,U)) and sum(int(a)*z for a,z in zip(B,nn))>dd*d:den,nums=dd,nn
            return dict(weights=nums,denominator=den,minimum=sum(int(a)*z for a,z in zip(B,nums)),counts=restr)
        assert res.success
        part=[i for i,x in enumerate(res.x) if abs(round(x)-x)>1e-6]
        assert part
        j=max(part,key=lambda i:(entries[i][0]>=5,abs(res.x[i]-round(res.x[i]))));q=floor(res.x[j])
        unit=np.array([int(i==j) for i in flags])
        return dict(type=entries[j],split=q,low=tree(np.vstack([A,-unit]),np.append(B,-q),restr+[(j,-1,-q)]),high=tree(np.vstack([A,unit]),np.append(B,q+1),restr+[(j,1,q+1)]))
    return tree(A,B,[])
proofs=[prove(c) for c in out];(w/'split-cuts.json').write_text(json.dumps(proofs)+'\n')
print(json.dumps(proofs))

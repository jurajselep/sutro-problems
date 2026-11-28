"""Find a small subset of accepted count bounds sufficient for the new cut."""
from z3 import *

c,n0,n1,n4,m,q,t,p,q1,e,r,d,H,g,D=Ints('c n0 n1 n4 m q t p q1 e r d H g D')
vs=(c,n0,n1,n4,m,q,t,p,q1,e,r,d,H,g,D)
constraints = {
    'hc1':31<=c+n1, 'hc4':28<=c+n4, 'hcut3':93<=3*n4+m+3*q,
    'he':12<=e,'hspill':13<=q+e,'hr9':34<=r,
    'hreserve0':n0+3*p+d+32<=t,'hreserve1':p+2*d+32<=2*q1,
    'hcap':n1+n4+m+q+t+p+q1+e+r<=387,
    'hgl':c<=4*g,'hgu':4*g<=c+3,'hI':c+g+120<=H,
    'hf4':H<=n1+m+2*p+d+4,'hf9':H+22<=c+n1+2*p+r+d,
    'hm9':2*H<=c+n0+4*p+r+2*d+10,'hl4':2*H+24<=c+2*n0+2*m+4*p+2*d,
    'hl9':2*H+76<=3*c+2*n0+4*p+2*r+2*d,
    'hcopyR4':2*H+88<=c+n0+2*m+t+2*p,'hphys':H<=2*p+D,
    'hv4':D<=n1+m+d+4,'hv9':D+22<=c+n1+r+d,
    'hvc9':2*D<=c+n0+r+2*d+10,
    'overlap':Or(q>=3,And(q==2,95<=3*n4+m+q+q-2+1),And(q==1,95<=3*n4+m),And(q==0,96<=3*n4+m)),
    'finals':Or(q>=3,And(q==2,39<=n4+m),And(q==1,42<=n4+m),And(q==0,43<=n4+m)),
    'alt1':Or(40<=p,121<=H),
    'alt2':Or(2*H+29<=m+t+2*p,2*H<=n0+m+4*p+36),
    'alt3':Or(2*H+55<=c+t+2*p+r,2*H<=c+n0+4*p+r+10),
    'alt4':Or(And(3*c+g+152<=4*p,39<=p),5*c+485<=4*H),
    'new':1920+22*D<=30*(4+m+n0+d)+26*p,
}
# q=2 implies 92 <= 3*n4+m in the accepted count interface.
constraints['overlap'] = Or(q>=3,And(q==2,92<=3*n4+m),And(q==1,95<=3*n4+m),And(q==0,96<=3*n4+m))

def solve(keys):
    slv=Solver()
    slv.add(*(v>=0 for v in vs))
    slv.add(*(constraints[k] for k in keys))
    ans=slv.check()
    return ans, slv.model() if ans==sat else None

if __name__=='__main__':
    keep=list(constraints)
    ans,model=solve(keep)
    print(ans,model)
    if ans==unsat:
        for k in list(keep):
            trial=[x for x in keep if x!=k]
            if solve(trial)[0]==unsat:
                keep=trial
        print(keep)

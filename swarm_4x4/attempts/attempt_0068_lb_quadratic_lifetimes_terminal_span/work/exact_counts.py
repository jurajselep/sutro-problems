"""Independent enumeration of the inequalities in LowerBound.small_tiers."""
from collections import Counter
from z3 import Ints, Solver, Or, sat

def run(cap, cut=False):
    variables = Ints("c n0 n1 n4 m4 q4 t p q1 e4 r9")
    c,n0,n1,n4,m4,q4,t,p,q1,e4,r9=variables
    s=Solver()
    s.add(*(v >= 0 for v in variables), c+n0>=32,c+n1>=31,c+n4>=28,
          t>=n0+2*p+64,t>=n0+3*p+32, 536+5*c<=2*t+2*m4+4*p,
          p+32<=2*q1,Or(538+5*c<=2*t+2*m4+4*p,408+5*c<=2*n0+2*m4+8*p),
          528+5*c<=4*(n1+m4+q1)+6*p,93<=3*n4+m4+3*q4,e4>=12,
          e4+q4>=13,Or(q4>=3,96<=3*n4+m4+2*q4),t+m4>=196,r9>=34,
          656+3*c<=2*t+2*n0+4*m4+4*p,756<=2*t+2*n0+4*r9+c+4*p,
          Or(588+3*c<=2*t+2*r9+4*p,522+3*c<=2*t+2*r9+2*p),
          t+n1+p+q1+n4+m4+q4+e4+r9<=cap-58)
    if cut:
        s.add(Or(q4!=1,3*n4+m4>=95))
    rows=[]
    while s.check()==sat:
        m=s.model()
        row=tuple(m[v].as_long() for v in variables)
        rows.append(row)
        s.add(Or(*(v!=n for v,n in zip(variables,row))))
    return rows

if __name__=='__main__':
    for cap in (435,436,437):
        for cut in (False,True):
            rows=run(cap,cut)
            print(cap,cut,len(rows),len({(c,p,n4,m4,t) for c,_,_,n4,m4,_,t,p,*_ in rows}),
                  Counter((r[7],r[5]) for r in rows))

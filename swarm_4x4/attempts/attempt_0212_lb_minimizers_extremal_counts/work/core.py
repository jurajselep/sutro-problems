from z3 import *
p,c,v,n0,n1,n4,m4,q4,t0,q1,e4,r9,d,h,g=Ints('p c v n0 n1 n4 m4 q4 t0 q1 e4 r9 d h g')
base=dict(
 touch1=31<=c+n1,touch4=28<=c+n4,cut=93<=3*n4+m4+3*q4,exit4=12<=e4,spill4=13<=q4+e4,cut9=34<=r9,
 reserve0=n0+3*p+d+32<=t0,reserve1=p+2*d+32<=2*q1,cap=n1+n4+m4+q4+t0+p+q1+e4+r9<=386,
 floor=And(c<=4*g,4*g<=c+3,c+g+120<=h),vis=Implies(Or(p<=38,4*p<152+3*c+g), 5*c+485<=4*h),
 tier4=h<=n1+m4+2*p+d+4,tier9=h+22<=c+n1+2*p+r9+d,combined9=2*h<=c+n0+4*p+r9+2*d+10,
 hall4=2*h+24<=c+2*n0+2*m4+4*p+2*d,hall9=2*h+76<=3*c+2*n0+4*p+2*r9+2*d,
 copy4=2*h+88<=c+n0+2*m4+t0+2*p,phys=h<=2*p+v,
 cv4=v+If(n4<28,3,0)<=n1+m4+d+4,cv9=v+22<=n1+r9+d,orig9=2*v<=c+n0+r9+2*d+10,
 overlap=And(Implies(q4==0,96<=3*n4+m4),Implies(q4==1,95<=3*n4+m4),Implies(q4==2,92<=3*n4+m4)),
 finals=And(Implies(q4==0,43<=n4+m4),Implies(q4==1,42<=n4+m4),Implies(q4==2,39<=n4+m4)),
 create4=Or(2*h+29<=m4+t0+2*p,2*h<=n0+m4+4*p+36),
 create9=Or(2*h+55<=c+t0+2*p+r9,2*h<=c+n0+4*p+r9+10))
for P,C,V in [(36,1,51),(37,2,50),(38,2,48),(40,2,43)]:
 for short in (True,False):
    s=Solver()
    s.add(*[x>=0 for x in [n0,n1,n4,m4,q4,t0,q1,e4,r9,d,h,g]],p==P,c==C,v==V, (n4<28)==short)
    for k,e in base.items():s.assert_and_track(e,k)
    r=s.check()
    print(P,C,V,short,r,s.unsat_core() if r==unsat else s.model())

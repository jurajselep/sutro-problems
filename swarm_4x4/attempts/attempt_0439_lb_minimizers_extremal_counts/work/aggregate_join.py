from collections import Counter
from z3 import And, If, Ints, Or, Solver, sat
from peer_arithmetic import constraints, vs, c,n0,n1,n4,m,q,t,p,q1,e,r,d,H,g,D
from join_integer import profiles

clean,mixed,r16,r25=Ints('clean mixed r16 r25')
S=4+m+n0
base = [v >= 0 for v in (*vs,clean,mixed,r16,r25)]
base += [v for k,v in constraints.items() if k not in {'new','overlap'}]
# The stronger budget includes (r16 - 20) and (r25 - 10).
base += [r16>=20,r25>=10,n1+n4+m+q+t+p+q1+e+r+r16+r25<=417]
base += [Or(q>=3,96<=3*n4+m+q+2*If(q>=1,q-1,0))]
base += [480+5*clean<=4*D+8*p,
         Or(And(p>=39,4*p>=152+3*clean+(clean+3)/4),485+5*clean<=4*D+8*p)]
arrival=[32+2*D+mixed<=clean+2*(S+d),Or(mixed>0,32+2*D<=clean+2*S)]
component=[6*(32+D)<=6*(S+d)+2*clean+2*p]
for label, extra in [('parity',[]),('joined',arrival),('conditional component',arrival+component)]:
    survivors=[]
    for P,C,V,B,Z,M,N in profiles:
        if (P,C,V,B,Z,M,N)==(40,2,44,4,0,2,2):
            continue
        s=Solver()
        s.add(*base, *extra, p==P,c==C,D==V,2*clean<=B,
              480+2*M+N+2*B+clean+8*Z<=4*D+8*p)
        if s.check()==sat:
            survivors.append((P,C,V,B,Z,M,N))
    print(label, len(survivors), Counter(x[:3] for x in survivors))

from baseline import enumerate_rows
from itertools import combinations
rows=enumerate_rows(438,True)
tests={
    'spill_pair9': lambda c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d: 142 <= r9+n1+d+2*p,
    'spill_copy9': lambda c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d: 380 <= t0+n0+2*r9+2*p+(c//2),
    'spill_dual9': lambda c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d: 230 <= n0+r9+2*d+4*p,
    'spill_charge9': lambda c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d: 295 <= t0+r9+2*p or 230 <= n0+r9+4*p,
    'overlap4': lambda c,n0,n1,n4,m4,q4,*_: q4>=2 or 96 <= 3*n4+m4+q4,
}
for i in range(1, len(tests)+1):
    for ks in combinations(tests,i):
        survivors=[row for row in rows if all(tests[k](*row) for k in ks)]
        print(ks,len(survivors))
        if not survivors: exit()

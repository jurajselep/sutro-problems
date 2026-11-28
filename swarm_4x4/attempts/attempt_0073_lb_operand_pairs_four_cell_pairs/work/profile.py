from collections import Counter
from pair_probe import solve
rows = solve(437,True,False,False).rows
names = 'c n0 n1 n4 m4 q4 t0 p q1 e4 r9 r16 r25'.split()
for i in range(len(names)):
    print(names[i], Counter(r[i] for r in rows))
for loss in range(4):
    s = sorted(r for r in rows if 528+5*r[0]+4*loss <= 4*(r[2]+r[4]+r[8])+6*r[7])
    print("cover waste",loss,len(s))
    if s: print(dict(zip(names,s[0])))
for r in sorted(rows):
    print(r, 'slack', 4*(r[2]+r[4]+r[8])+6*r[7]-(528+5*r[0]))

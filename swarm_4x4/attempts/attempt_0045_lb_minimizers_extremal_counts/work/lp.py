import numpy as np
from scipy.optimize import linprog
from itertools import product
names='c n0 n1 n4 m4 q4 t0 p q1 e4 r9'.split()
def coeff(text):
    out=np.zeros(len(names))
    for term in text.split():
        i, value = term.split(':')
        out[names.index(i)]=float(value)
    return out
raw=[
('c:1 n0:1',32),('c:1 n1:1',31),('c:1 n4:1',28),
('n4:3 m4:1 q4:4',95),('t0:1 n0:-1 p:-2',64),
('t0:1 n0:-1 p:-3',32),('t0:2 m4:2 p:4 c:-5',536),
('q1:2 p:-1',32),('n4:3 m4:1 q4:3',93),
('e4:1',12),('e4:1 q4:1',13),('r9:1',34),
]
for q,h4,h9 in product(range(2), repeat=3):
    cons = raw + [
        [('n4:3 m4:1 q4:2',96),('q4:1',3)][q],
        [('t0:2 m4:2 p:4 c:-5',538),('n0:2 m4:2 p:8 c:-5',408)][h4],
        [('t0:2 r9:2 p:4 c:-3',588),('t0:2 r9:2 p:2 c:-3',522)][h9],
    ]
    if not q:
        cons.append(('q4:-1',-2))
    target = coeff('n1:1 n4:1 m4:1 q4:1 t0:1 p:1 q1:1 e4:1 r9:1')
    out=linprog(target,A_ub=[-coeff(row) for row,_ in cons],b_ub=[-b for _,b in cons],method='highs')
    print((q,h4,h9),out.fun)
    print(dict(zip(names, np.round(out.x,3))))
    print(np.round(-out.ineqlin.marginals,3))

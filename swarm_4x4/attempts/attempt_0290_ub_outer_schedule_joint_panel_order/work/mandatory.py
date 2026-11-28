"""Reduced cost pruning from exact prices on mandatory live cliques."""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from duals import reads, SCALE

def tier_support(birth, end, limit, cap, extra):
    n=len(birth)
    cliques=set(extra)
    for gap in range(max(end)):
        live=tuple(v for v in range(n) if birth[v]<=gap<end[v])
        cliques.add(live)
    largest=[]
    for live in sorted(cliques,key=lambda x:(-len(x),x)):
        members=set(live)
        if all(not members<=s for s in largest):
            largest.append(members)
    rhs,rows,cols,labels=[],[],[],[]
    for live in largest:
        for tier in range(limit):
            capacity=2*tier+1
            if capacity>=len(live):
                break
            rows.extend([len(rhs)]*len(live))
            cols.extend(v*limit+tier for v in sorted(live))
            rhs.append(capacity)
            labels.append((sorted(live),tier+1,capacity))
    A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(rhs),n*limit)).tocsc()
    E=coo_matrix((np.ones(n*limit),(np.repeat(np.arange(n),limit),np.arange(n*limit))),
                 shape=(n,n*limit)).tocsc()
    objective=reads[:,None]*np.arange(1,limit+1)
    lp=linprog(objective.ravel(),A_ub=A,b_ub=rhs,A_eq=E,b_eq=np.ones(n),
               bounds=(0,None),method='highs')
    assert lp.success
    prices=np.rint(np.maximum(0,-lp.ineqlin.marginals)*SCALE).astype(np.int64)
    reduced=objective*SCALE+(A.T.astype(np.int64)@prices).reshape(n,limit)
    minima=reduced.min(axis=1)
    floor=int(minima.sum()-prices@rhs)
    supports={}
    for v in range(n):
        supports[v]=[t+1 for t in range(limit) if floor+reduced[v,t]-minima[v]<=cap*SCALE]
    slack=cap*SCALE-floor
    saturated=[label for label,price in zip(labels,prices) if price>slack]
    return floor/SCALE, supports, saturated

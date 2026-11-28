"""Exact full-trace allocator with a descending-tier relay constraint."""
import math

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix, vstack

from search import ea, input_routes


def allocate(trace, root, cap, timeout=1.0):
    n,birth,end,reads,cliques,_=ea.extract_liveness_and_cliques(trace)
    _,copies,_=input_routes(trace)
    nodes=[root]+[trace.ops[i].dest for i in copies[root]]
    tiers=np.arange(1,9)
    width=len(tiers)
    cols=np.arange(n*width).reshape(n,width)
    eq=coo_matrix((np.ones(n*width),(np.repeat(np.arange(n),width),cols.ravel())),
                  shape=(n,n*width)).tocsc()
    row=[]
    col=[]
    val=[]
    limit=[]

    def inequality(indices, coefficients, bound):
        row.extend([len(limit)]*len(indices))
        col.extend(indices)
        val.extend(coefficients)
        limit.append(bound)

    for clique in cliques:
        for j,t in enumerate(tiers):
            capacity=2*t-1
            if len(clique)>capacity:
                inequality(cols[clique,j],np.ones(len(clique)),capacity)
    for earlier,later in zip(nodes,nodes[1:]):
        inequality(np.r_[cols[later],cols[earlier]],np.r_[tiers,-tiers],-1)
    ub=coo_matrix((val,(row,col)),shape=(len(limit),n*width)).tocsc()
    cost=(np.array(reads)[:,None]*tiers).ravel()
    lp=linprog(cost,A_ub=ub,b_ub=limit,A_eq=eq,b_eq=np.ones(n),bounds=(0,1),method='highs')
    if lp.status==2:
        return None,10**9,True
    if not lp.success:
        return None,10**9,False
    bound=math.ceil(lp.fun-1e-7)
    if bound>cap:
        return None,bound,True
    x=lp.x
    if np.max(np.abs(x-np.rint(x)))>1e-6:
        mat=vstack((eq,ub,cost[None,:]),format='csc')
        mip=milp(cost,integrality=np.ones(n*width),bounds=Bounds(0,1),
                 constraints=LinearConstraint(mat,np.r_[np.ones(n),np.full(len(limit)+1,-np.inf)],
                                              np.r_[np.ones(n),limit,cap]),
                 options={'time_limit':timeout,'mip_rel_gap':0})
        if mip.status==2:
            return None,cap+1,True
        if not mip.success:
            return None,10**9,False
        x=mip.x
    assignment=np.rint(x).reshape(n,width).argmax(axis=1)+1
    address=ea.color_tiers_fast(n,birth,end,reads,assignment)
    return address,int(assignment@reads),True

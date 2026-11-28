"""Full-trace optimization with an exact tier-one relay/add handoff."""
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix, vstack

from packet import ea


def allocate(trace, pinned, cap, descending=()):
    n,birth,end,reads,cliques,_=ea.extract_liveness_and_cliques(trace)
    tiers=np.arange(1,9)
    cols=np.arange(n*len(tiers)).reshape(n,-1)
    objective=(np.asarray(reads)[:,None]*tiers).ravel()
    eq=coo_matrix((np.ones(cols.size),(np.repeat(np.arange(n),len(tiers)),cols.ravel())),
                  shape=(n,cols.size)).tocsc()
    row,col,data,limits=[],[],[],[]
    capacity=2*tiers-1
    for clique in cliques:
        for i in np.flatnonzero(capacity<len(clique)):
            row.extend([len(limits)]*len(clique))
            col.extend(cols[clique,i])
            data.extend([1]*len(clique))
            limits.append(capacity[i])
    for earlier,later in zip(descending,descending[1:]):
        row.extend([len(limits)]*(2*len(tiers)))
        col.extend(cols[earlier])
        col.extend(cols[later])
        data.extend(-tiers)
        data.extend(tiers)
        limits.append(-1)
    ub=coo_matrix((data,(row,col)),shape=(len(limits),cols.size)).tocsc()
    low=np.zeros(cols.size)
    high=np.ones(cols.size)
    for value in pinned:
        low[cols[value,0]]=1
        high[cols[value,1:]]=0
    lp=linprog(objective,A_ub=ub,b_ub=limits,A_eq=eq,b_eq=np.ones(n),
               bounds=np.column_stack((low,high)),method='highs')
    if lp.status==2 or (lp.success and lp.fun>cap+1e-7):
        return None,cap+1,True
    if not lp.success:
        return None,10**9,False
    x=lp.x
    if np.max(np.abs(x-np.rint(x)))>1e-6:
        matrix=vstack((eq,ub,objective[None,:]),format='csc')
        result=milp(objective,integrality=np.ones(cols.size),bounds=Bounds(low,high),
                    constraints=LinearConstraint(matrix,np.r_[np.ones(n),np.full(len(limits)+1,-np.inf)],
                                                 np.r_[np.ones(n),limits,cap]),
                    options={'time_limit':.5,'mip_rel_gap':0})
        if result.status==2:
            return None,cap+1,True
        if not result.success:
            return None,10**9,False
        x=result.x
    assignment=np.rint(x).reshape(n,-1).argmax(axis=1)+1
    assert all(assignment[v]==1 for v in pinned)
    assert all(assignment[a]>assignment[b] for a,b in zip(descending,descending[1:]))
    return ea.color_tiers_fast(n,birth,end,reads,assignment),int(assignment@reads),True


def handoffs(trace,root,copies,uses):
    """Constrain each adjacent relay use/add pair, one at a time."""
    relay=trace.ops[copies[root][0]].dest
    for pos,arg in uses[root]:
        product=trace.ops[pos]
        if product.srcs[arg]!=relay or pos+1>=len(trace.ops):
            continue
        add=trace.ops[pos+1]
        if add.code=='add' and product.dest in add.srcs:
            yield product.dest,add.dest

"""Transport exact integer tier-capacity certificates by gate identity."""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from separator import *

V = len(addresses)
T = 8
SCALE = 1000000
reads = np.array([len(uses[v])+(v in base.outputs) for v in range(V)])
tiers = np.arange(1,T+1)
caps = 2*tiers-1
cost = reads[:,None]*tiers
A_EQ = coo_matrix((np.ones(V*T),(np.repeat(np.arange(V),T),np.arange(V*T))),
                  shape=(V,V*T)).tocsc()
orig = np.array(identity)
birth_id = np.array([producer.get(v,n) for v in range(V)])
read_id = np.array([(uses[v]+[n]*(4-len(uses[v])))[:4] for v in range(V)])
assert max(map(len,uses.values()))<=4
outs = np.array(base.outputs)

def intervals(order):
    position = np.empty(n+1,dtype=int)
    position[np.asarray(order)] = orig
    position[n] = -1
    birth = position[birth_id]+1
    end = position[read_id].max(axis=1)+1
    end[outs] = n+1
    return birth,end

def prices(order):
    birth,end = intervals(order)
    occ = (birth[None,:] <= np.arange(n+1)[:,None]) & (end[None,:] > np.arange(n+1)[:,None])
    verts = {}
    for cut,row in enumerate(occ):
        members = tuple(np.flatnonzero(row))
        verts.setdefault(members,cut)
    cliques = []
    for members in sorted(verts,key=len,reverse=True):
        s = set(members)
        if all(not s<=prior for prior in cliques):
            cliques.append(s)
    rows,cols,rhs,labels = [],[],[],[]
    for live in cliques:
        cut=verts[tuple(sorted(live))]
        for t, cap in enumerate(caps):
            if len(live) <= cap:
                break
            rows.extend([len(rhs)]*len(live))
            cols.extend(v*T+t for v in live)
            rhs.append(cap)
            labels.append((cut,t))
    A = coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(rhs),V*T)).tocsc()
    r = linprog(cost.ravel(),A_ub=A,b_ub=rhs,A_eq=A_EQ,b_eq=np.ones(V),
                bounds=(0,None),method='highs')
    assert r.success
    prices = np.rint(np.maximum(0,-r.ineqlin.marginals)*SCALE).astype(np.int64)
    penalty = int(prices@rhs)
    # Tag a live cut by either the following gate or the preceding gate.
    # Transporting nonnegative prices preserves dual feasibility when value
    # costs are recomputed from those actual half-open live intervals.
    before=np.zeros((n+2,T),dtype=np.int64)
    after=before.copy()
    for (g,t), p in zip(labels,prices):
        before[order[g] if g<n else n+1,t] += p
        after[order[g-1] if g else n,t] += p
    return r.fun, penalty, before, after

def apply(order, b, e, cert):
    _,penalty,before,after = cert
    f = np.r_[order,n+1]
    g = np.r_[n,order]
    bounds=[]
    for mapped in (before[f],after[g]):
        prefix=np.vstack([np.zeros(T,dtype=np.int64),np.cumsum(mapped,axis=0)])
        priced = cost*SCALE + prefix[e]-prefix[b]
        minima = np.minimum(priced.min(axis=1),reads*(T+1)*SCALE)
        total=int(minima.sum())-penalty
        bounds.append((total+SCALE-1)//SCALE)
    return max(bounds)

if __name__=='__main__':
    c=prices(identity)
    print('LP',c[0],'mapped floor',apply(identity,*intervals(identity),c))

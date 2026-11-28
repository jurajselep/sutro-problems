"""Integer dual prices for cliques forced by a window DAG and displacement band."""
from collections import defaultdict

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def price_window(ops, left, right, band, movable, birth, end, reads, residual):
    values = sorted(movable)
    ids = {v: i for i,v in enumerate(values)}
    capacities = {}
    sources = defaultdict(list)
    parents = []
    earliest = {}
    for k, op in enumerate(ops,left+1):
        parents.append({birth[s] for s in op.srcs if birth[s]>left})
        earliest[k]=max([left+1,k-band]+[earliest[p]+1 for p in parents[-1]])
        for s in op.srcs:
            sources[s].append(k)
    latest = {k:min(right,k+band) for k in earliest}
    for k, preds in reversed(list(enumerate(parents,left+1))):
        for p in preds:
            latest[p]=min(latest[p],latest[k]-1)

    def add(clique, spare):
        if not clique:
            return
        key=tuple(clique)
        if key not in capacities:
            capacities[key]=list(spare)
        else:
            capacities[key]=list(map(min,zip(capacities[key],spare)))

    for gap, spare in enumerate(residual):
        if gap <= left or gap >= right:
            add([ids[v] for v in values if birth[v]<=gap<end[v]], spare)
        else:
            add([ids[v] for v in values if latest.get(birth[v],birth[v])<=gap and
                 (end[v]>right or any(earliest[k]>gap for k in sources[v]))],spare)

    # Also price values forced live immediately before each specific operation,
    # even when that operation can move across many different indexed gaps.
    ancestors = {}
    for k,preds in enumerate(parents,left+1):
        ancestors[k]=preds.union(*(ancestors[p] for p in preds))
    for k in earliest:
        add([ids[v] for v in values if (birth[v]<=left or birth[v] in ancestors[k]) and
             (end[v]>right or any(k == use or k in ancestors[use] for use in sources[v]))],
            residual[left])

    rows, cols, caps = [], [], []
    for clique, spare in capacities.items():
        for t,cap in enumerate(spare):
            if cap>=len(clique):
                continue
            rows.extend([len(caps)]*len(clique))
            cols.extend(7*v+t for v in clique)
            caps.append(cap)
    n=len(values)
    base=np.asarray([[reads[v]*t for t in range(1,8)] for v in values], dtype=np.int64)
    eq = coo_matrix((np.ones(7*n),(np.repeat(np.arange(n),7),np.arange(7*n))),
                    shape=(n,7*n)).tocsc()
    if not caps:
        return dict(zip(values,128*base)),0,0
    matrix=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(caps),7*n)).tocsc()
    opt=linprog(base.ravel(),A_ub=matrix,b_ub=caps,A_eq=eq,b_eq=np.ones(n),
                bounds=(0,None),method='highs',options={'threads':1})
    if not opt.success:
        raise RuntimeError(opt.message)
    dual=np.maximum(0,np.rint(-128*opt.ineqlin.marginals)).astype(np.int64)
    adj=128*base.ravel()+np.asarray(matrix.T @ dual,dtype=np.int64)
    offset=int(dual @ np.asarray(caps,dtype=np.int64))
    floor=int((sum(adj.reshape(n,7).min(axis=1))-offset+127)//128)
    return dict(zip(values,adj.reshape(n,7))),offset,floor

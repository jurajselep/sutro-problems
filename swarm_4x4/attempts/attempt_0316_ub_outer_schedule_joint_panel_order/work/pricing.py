"""Integer capacity-price lower bound on all topological orders in a window."""
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog


def indexed_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def mandatory(trace, left, right, relevant, slots, users, dependencies):
    m = len(dependencies)
    preceding = list(dependencies)
    for i, mask in enumerate(dependencies):
        for prior in indexed_bits(mask):
            preceding[i] |= preceding[prior]
    following = [0]*m
    for i, mask in enumerate(preceding):
        for prior in indexed_bits(mask):
            following[prior] |= 1 << i
    use_masks = [sum(1 << i for i in u) for u in users]
    constraints = {}
    for i in range(m):
        for after in (False,True):
            born = preceding[i] | ((1<<i) if after else 0)
            certain_uses = following[i] | (0 if after else (1<<i))
            mask = 0
            caps = list(range(1,14,2))
            for v in relevant:
                producer = trace.birth[v]-left-1
                if producer>=0 and not (born>>producer)&1:
                    continue
                if trace.end[v]<=right and not use_masks[v]&certain_uses:
                    continue
                if v in slots:
                    mask |= 1 << slots[v]
                else:
                    caps[trace.tiers[v]-1] -= 1
            if not mask:
                continue
            if mask in constraints:
                caps = [min(a,b) for a,b in zip(caps,constraints[mask])]
            constraints[mask] = caps
    return constraints


def price(reads, rows):
    n=len(reads)
    tiers = len(next(iter(rows.values()))) if rows else 7
    all_tiers = np.arange(1,tiers+1)
    raw = np.asarray(reads)[:,None]*all_tiers
    r,c,rhs,labels = [],[],[],[]
    for mask,caps in rows.items():
        ids = list(indexed_bits(mask))
        for tier, cap in enumerate(caps):
            if len(ids)<=cap:
                continue
            r.extend([len(rhs)]*len(ids))
            c.extend(v*tiers+tier for v in ids)
            rhs.append(cap)
            labels.append((ids,tier))
    inequalities = coo_matrix((np.ones(len(r)),(r,c)),shape=(len(rhs),n*tiers)).tocsc()
    equalities = coo_matrix((np.ones(n*tiers),
                (np.repeat(np.arange(n),tiers),np.arange(n*tiers))),shape=(n,n*tiers)).tocsc()
    lp = linprog(raw.ravel(),A_ub=inequalities,b_ub=rhs,
                 A_eq=equalities,b_eq=np.ones(n),method="highs")
    if not lp.success:
        raise RuntimeError(lp.message)
    adjusted = raw*1024
    charge=0
    priced=[]
    for (ids,tier),cap,marginal in zip(labels,rhs,lp.ineqlin.marginals):
        price=max(0,round(-marginal*1024))
        adjusted[ids,tier] += price
        charge += price*cap
        if price:
            priced.append((sum(1<<i for i in ids),tier+1,cap,price))
    least=adjusted.min(axis=1)
    return int(least.sum()-charge), (adjusted-least[:,None]).tolist(), priced

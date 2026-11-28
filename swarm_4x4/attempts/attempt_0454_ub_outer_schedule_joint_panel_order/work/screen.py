"""Integer-replay capacity prices at matched fixed-operation cuts."""
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from beam import Panel, ea

SCALE = 10**7
TIERS = 8
TIER_READS = SCALE * np.arange(1, TIERS + 2, dtype=np.int64)
CAPS = 2 * np.arange(1, TIERS + 1) - 1


def cuts(pg):
    gap = rank = 0
    yield gap, rank
    for op in pg.ops:
        if op.code == 'add':
            rank += 1
        else:
            gap += 1
            rank = 0
        yield gap, rank


def lifetimes(pg):
    n = len(pg.ops) + 32
    b = np.zeros(n, dtype=np.int64)
    d = np.zeros(n, dtype=np.int64)
    w = np.zeros(n, dtype=np.int64)
    for i,op in enumerate(pg.ops,1):
        b[op.dest] = i
        for v in op.srcs:
            d[v] = i
            w[v] += 1
    for v in pg.outputs:
        d[v] = len(pg.ops)+1
        w[v] += 1
    assert (d>b).all()
    return b,d,w


class Prices:
    def __init__(self, pg):
        b,d,w = lifetimes(pg)
        nv = len(b)
        active = (b[:,None]<=np.arange(len(pg.ops)+1)) & (d[:,None]>np.arange(len(pg.ops)+1))
        iv,g = active.nonzero()
        tier = np.arange(TIERS)
        aub = coo_matrix((np.ones(len(iv)*TIERS),
                         ((g[:,None]*TIERS+tier).ravel(),
                          (iv[:,None]*TIERS+tier).ravel())),
                         shape=((len(pg.ops)+1)*TIERS,nv*TIERS)).tocsc()
        aeq = coo_matrix((np.ones(nv*TIERS),
                         (np.repeat(np.arange(nv),TIERS),np.arange(nv*TIERS))),
                         shape=(nv,nv*TIERS)).tocsc()
        result = linprog((w[:,None]*(tier+1)).ravel(), A_ub=aub,
                         b_ub=np.tile(CAPS,len(pg.ops)+1),A_eq=aeq,
                         b_eq=np.ones(nv),bounds=(0,None),method='highs')
        assert result.success
        self.lp = result.fun
        prices = np.maximum(0,np.rint(-result.ineqlin.marginals*SCALE)).astype(np.int64)
        prices = prices.reshape(-1,TIERS)
        self.offset = int(prices.sum(axis=0) @ CAPS)
        self.prices = [(g,r,p) for (g,r),p in zip(cuts(pg),prices) if p.any()]
        self.nfixed = sum(op.code!='add' for op in pg.ops)

    def matrices(self, pg):
        end = np.zeros(self.nfixed+1, dtype=np.int64)
        base = np.zeros_like(end)
        for i,(g,r) in enumerate(cuts(pg)):
            end[g] = r
            if not r:
                base[g] = i
        forward = np.zeros((len(pg.ops)+2,TIERS+1),dtype=np.int64)
        backward = np.zeros_like(forward)
        for g,r,row in self.prices:
            i = base[g] + min(r,end[g])
            forward[i+1,:TIERS] += row
            backward[base[g]+max(0,end[g]-self.ranks[g]+r)+1,:TIERS] += row
        return np.cumsum(forward,axis=0),np.cumsum(backward,axis=0)

    def bound(self, pg):
        return self.bound_prepared(pg, lifetimes(pg))

    def bound_prepared(self, pg, lifetime):
        b,d,w = lifetime
        return max(int(np.min(w[:,None]*TIER_READS + m[d]-m[b],axis=1).sum())-self.offset
                   for m in self.matrices(pg))


def prices_for(pg):
    p = Prices(pg)
    p.ranks = dict(cuts(pg))
    return p


def main():
    base = Path(__file__).resolve().parent
    pg = ea.parse_ir_to_ssa((base/'control.ir').read_text())[0]
    p = prices_for(pg)
    print('control',p.lp,p.bound(pg)/SCALE,'support',len(p.prices))
    for name in ('pilot.ir','walk.ir','calibration.ir'):
        q = ea.parse_ir_to_ssa((base/name).read_text())[0]
        print(name,p.bound(q)/SCALE)


if __name__ == '__main__':
    main()

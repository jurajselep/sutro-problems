"""Replay exact integer cut prices on a modified complete instruction order."""
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(next(Path(__file__).resolve().parents[2].glob('attempt_0106*/work'))))
from price import SCALE, Screen


class Replay:
    def __init__(self, base):
        model = Screen(base, 8)
        self.prices = np.diff(np.array(model.prefixes),axis=1)
        self.tiers = model.tier
        self.capacity = 2*self.tiers-1

    def bound(self, order, birth, end, reads, eligible):
        # Penalty at a cut may be placed arbitrarily. Missing event labels,
        # including freshly inserted copies, carry zero rent by default.
        labels = [v-32 if 32<=v<31+self.prices.shape[1] else self.prices.shape[1] for v in order]
        labels += [self.prices.shape[1]-1]
        padded = np.concatenate((self.prices,np.zeros((len(self.prices),1,len(self.tiers)),dtype='int64')),axis=1)
        rows = padded[:,labels,:]
        pref = np.concatenate((np.zeros_like(rows[:,:1,:]),rows.cumsum(axis=1,dtype='int64')),axis=1)
        prices = pref[:,end,:]-pref[:,birth,:]+SCALE*np.asarray(reads)[None,:,None]*self.tiers
        minima = prices.min(axis=2)
        # Requiring at least one eligible value in tier one adds at least
        # the cheapest such forced choice to the sum of independent minima.
        extra = (prices[:,eligible,0]-minima[:,eligible]).min(axis=1)
        return int((minima.sum(axis=1)+extra-(rows*self.capacity).sum(axis=(1,2))).max())


def lifetimes(p):
    n=32+len(p.ops)
    birth=[0]*32+list(range(1,len(p.ops)+1))
    end=[1]*32+birth[32:]
    reads=[0]*n
    for i,op in enumerate(p.ops,1):
        for v in op.srcs:
            end[v]=i
            reads[v]+=1
    for v in p.outputs:
        end[v]=len(p.ops)+1
        reads[v]+=1
    return birth,end,reads

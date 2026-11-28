"""Integer dual lower bounds on each modified interval-coloring problem."""
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0,str(next(Path(__file__).resolve().parents[2].glob('attempt_0106*/work'))))
from price import SCALE, Screen

class Rents:
    def __init__(self, seed):
        priced = Screen(seed,8)
        self.rents = np.diff(np.asarray(priced.prefixes),axis=1)
        self.tiers = priced.tier
        self.capacity = 2*self.tiers-1
        self.total = (self.rents*self.capacity).sum(axis=(1,2))

    def lower(self,p,raw,eligible,tier):
        n=len(p.ops)+32
        birth=np.r_[np.zeros(32,dtype=int),np.arange(1,len(p.ops)+1)]
        end=birth.copy()
        count=np.zeros(n,dtype=int)
        for i,o in enumerate(p.ops,1):
            for s in o.srcs:
                end[s]=i
                count[s]+=1
        for v in p.outputs:
            end[v]=len(p.ops)+1
            count[v]+=1
        # Surviving operations keep their old event's price. Dropped events
        # have no charge and the exit price follows the new exit.
        labels=[o.dest-32 for o in raw]+[self.rents.shape[1]-1]
        permuted=self.rents[:,labels,:]
        position=self.rents[:,:len(labels),:]
        rents=np.concatenate((permuted,position))
        prefixes=np.concatenate((np.zeros((len(rents),1,8),dtype=int),
                                 rents.cumsum(axis=1)),axis=1)
        cost=prefixes[:,end,:]-prefixes[:,birth,:]+SCALE*count[:,None]*self.tiers
        lowest=cost.min(axis=2)
        extra=(cost[:,eligible,tier-1]-lowest[:,eligible]).min(axis=1)
        bound=(lowest.sum(axis=1)+extra-(rents*self.capacity).sum(axis=(1,2))).max()
        return int(bound)

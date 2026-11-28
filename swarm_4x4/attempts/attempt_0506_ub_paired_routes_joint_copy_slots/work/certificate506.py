"""Replay rounded dual prices on the selected order and nearby slot menus."""
from collections import Counter

import numpy as np

from bridge506 import constraints
from search_scipy import Model, T, W, dyadic_bound
from semantic_scout import Trace, Transport

p = W/'lp9_9_order.ir'
b = [('A',3,3),('B',3,0),('C',13,8),('C',12,8),('C',13,15)]
trace = Trace(p)
base = Model(p,Counter({i:2 for i in range(113)}))
old = np.load(W/'lp9_9_prices.npy')
split = base.cuts*7
occupancy = np.pad(old[:split].reshape(-1,7),((0,0),(0,T-7)))
transport = Transport(base,trace.order,np.r_[occupancy.ravel(),old[split:]])
for slots in (2,3):
    model = Model(p,Counter({i:slots for i in range(113)}))
    for offset in (-1,*range(slots)):
        model.need[:]=0
        model.ban[:]=0
        if offset>=0:
            assert constraints(model,trace,trace.order,*b,'partial-first',0,2,'product',offset)
        for width in (2,T):
            num,den = max(dyadic_bound(model,transport.move(model,trace.order,mix),width)
                          for mix in (0,.5,1))
            print(f'tiers={T} slots={slots} offset={offset} width={width} {num}/{den}={num/den}',flush=True)

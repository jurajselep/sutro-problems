"""Reprice the selected arithmetic trace with optional handoff and extra slots."""
import argparse
from collections import Counter
import numpy as np

from bridge506 import constraints
from budget_master import enumerate_routes
from crossings import guides
from handoff import lp_prices
from integral import select
from search_scipy import W, Model, dyadic_bound
from semantic_scout import Trace, Transport

a=argparse.ArgumentParser()
a.add_argument('slots',type=int)
a.add_argument('offset',type=int)
a.add_argument('--cap',type=int,default=664)
a=a.parse_args()
p=W/'lp9_9_order.ir'
trace=Trace(p)
base=Model(p,Counter({i:2 for i in range(113)}))
transport=Transport(base,trace.order,np.load(W/'lp9_9_prices.npy'))
model=Model(p,Counter({i:a.slots for i in range(113)}))
if a.offset>=0:
    bridge=[('A',3,3),('B',3,0),('C',13,8),('C',12,8),('C',13,15)]
    constraints(model,trace,trace.order,*bridge,'partial-first',0,2,'product',a.offset)
fees=[g.warm(model,trace.order) for g in guides()]
fees.extend(transport.move(model,trace.order,mix) for mix in (0,.5,1))
warm=max(fees,key=lambda f:dyadic_bound(model,f,3)[0])
prices,bound,it,stage=lp_prices(model,warm,3,a.cap,80)
tag=f'loosen_{a.slots}_{a.offset}_{a.cap}'
print(tag,bound,it,stage,flush=True)
np.save(W/f'{tag}_prices.npy',prices)
if bound<=a.cap:
    _,ready,truncated=enumerate_routes(model,prices,3,a.cap,6500)
    print('menu',len(model.columns),ready,truncated,flush=True)
    if ready:
        select(model,a.cap,tag,lambda r,p:True,seconds=14)

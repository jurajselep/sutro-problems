"""Independently replay saved relaxed duals with explicit pairwise transitions."""
from pathlib import Path
import sys

import numpy as np

from free_master import arrays, CUTS, TIERS
from boundary import FREE_CAP
from semantic_scout import Trace


def replay(path):
    trace = Trace(path.with_suffix('.ir'))
    with np.load(path) as data:
        prices, scale, expected = data['prices'], int(data['scale']), int(data['bound'])
    assert prices.shape == (CUTS*TIERS,) and prices.min() >= 0 and scale > 0
    begin,end,reads = arrays(trace,trace.order)
    states = np.arange(1,1<<TIERS)
    occupancy = (states[:,None] & 1<<np.arange(TIERS)[None,:]) != 0
    area = prices.reshape(CUTS,TIERS) @ occupancy.T
    least = np.argmax(occupancy,axis=1) + 1
    count = [int(i).bit_count() for i in range(1<<TIERS)]
    pop = np.asarray(count)
    missing = states[None,:] & ~states[:,None]
    new = np.asarray([0]+list(least))[missing]
    capacity = np.tile(FREE_CAP,CUTS)
    inf = 10**15
    assert prices.sum()+100000*scale < inf
    copies = np.where(missing==0,0, least[:,None]+np.minimum(
        (pop[missing]-1)*np.minimum(new,least[:,None]),pop[missing]))
    gaps = copies*scale
    steps = np.where(missing==0,0,inf)
    lower = -int(prices@capacity)
    for root,(a,b) in enumerate(zip(begin,end)):
        best = np.where(pop[states]==1,area[a],inf)
        for cut in range(a+1,b+1):
            transition = gaps if cut%2 else steps
            best = (best[:,None]+transition).min(axis=0)+area[cut]+scale*reads[root,cut]*least
        lower += int(best.min())
    assert lower == expected and lower > 664*scale, (path,lower,expected)
    print(path.name,lower,scale,flush=True)


for spec in sys.argv[1:]:
    replay(Path(spec))

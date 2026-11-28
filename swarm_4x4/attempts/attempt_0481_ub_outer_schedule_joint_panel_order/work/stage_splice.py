"""Enumerate gaps for a connected staging pair and its closing multiply-add."""
import argparse
from itertools import product

from seam import deps, identity, scan, splice, targets

def stage_splices():
    for a,b in targets:
        p, = deps[b]-{a}
        if len(deps[p]) != 2:
            continue
        s,t = sorted(deps[p])
        for u,v in product(range(s-2,s+3),range(t-3,t+4)):
            if (u,v)==(s,t) or abs(u-v) not in (1,2,3) or min(u,v)<0:
                continue
            for x in range(max(u,v)+1,min(max(u,v)+10,b-1)):
                for y in range(x+1,min(b,x+5)):
                    pairs = sorted(zip((u,v,x,y),(s,t,p,b)))
                    positions,region = zip(*pairs)
                    yield splice(identity,region,positions),region,(a,b),max(u,v)

if __name__ == '__main__':
    scan('stage-splice',stage_splices(),.3)

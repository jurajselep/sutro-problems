"""Rebuild and independently audit the selected relay trace."""
import argparse
from collections import Counter
from pathlib import Path

import numpy as np

from search import HERE, describe, ea, input_routes
from probe import rebuild
from paired_price import Screen, SCALE


def signature(program):
    roots,_,_=input_routes(program)
    indexes=dict(enumerate(range(32)))
    arithmetic=[]
    for op in program.ops:
        if op.code=='copy':
            continue
        arithmetic.append((op.code,tuple(indexes[roots.get(v,v)] for v in op.srcs)))
        indexes[op.dest]=31+len(arithmetic)
    return arithmetic,tuple(indexes[v] for v in program.outputs)


def charges(p, addresses):
    charge=Counter()
    for op in p.ops:
        charge[op.code]+=sum(ea.addr_cost(addresses[v]) for v in op.srcs)
    charge['exit']=sum(ea.addr_cost(addresses[v]) for v in p.outputs)
    return dict(charge)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--witness',type=Path,default=HERE/'first_tie.ir')
    args=parser.parse_args()
    seed=HERE/'seed_0230.ir'
    p,pa=ea.parse_ir_to_ssa(seed.read_text())
    q=rebuild(p,{29:((113,115),(1,1,2,2))})
    assert signature(p)==signature(q)
    addr,score,exact=ea.solve_tier_exact(q,max_tier=8,time_limit=10)
    assert exact and score==665
    generated=ea.emit_ir_from_ssa(q,addr)
    assert generated==args.witness.read_text()
    _,copies,uses=input_routes(q)
    first,second=copies[29]
    assert q.ops[first].srcs==(29,) and q.ops[second].srcs==(q.ops[first].dest,)
    assert any(i<second and q.ops[i].srcs[j]==q.ops[first].dest for i,j in uses[29])
    print('route',describe(q,addr,29),'product indices',[i for i,j in uses[29]])
    control,ca=ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    print('control charges',charges(control,ca))
    print('seed charges',charges(p,pa))
    print('candidate charges',charges(q,addr))
    assert ea.verify_and_score_ir(generated)==score
    screen=Screen(q,8)
    floors=[]
    for prefix in screen.prefixes:
        price=np.diff(prefix,axis=0)
        assert np.all(price>=0)
        if np.any(price[:,-1]):
            continue
        fees=prefix[screen.e]-prefix[screen.b]+SCALE*screen.r[:,None]*screen.tier
        lower=int(fees.min(axis=1).sum()-(price*(2*screen.tier-1)).sum())
        floors.append(lower)
    assert max(floors)==score*SCALE
    print('unbounded-tier rational LP floors',[(v,SCALE,(v+SCALE-1)//SCALE) for v in floors])


if __name__=='__main__':
    main()

"""Reconstruct the selected event order and certify its fixed-trace cost."""
import argparse
import ast
from collections import Counter
from pathlib import Path

import numpy as np

from packet import ea, input_routes, packets, rebuild
from wide import Screen, SCALE


def audit(program, addresses):
    counts=Counter()
    for op in program.ops:
        counts[op.code]+=sum(ea.addr_cost(addresses[value]) for value in op.srcs)
    counts['exit']=sum(ea.addr_cost(addresses[value]) for value in program.outputs)
    return dict(counts)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--recipe',type=Path,default=Path('work/selected.recipe'))
    ap.add_argument('--witness',type=Path,default=Path('candidate/best_4x4.ir'))
    args=ap.parse_args()
    source,move,root,route,score,*_ = ast.literal_eval(args.recipe.read_text())
    base,base_addresses=ea.parse_ir_to_ssa(Path(source).read_text())
    print('source charges',audit(base,base_addresses))
    if move is not None:
        radius=abs(move[0]-move[2])
        base=next(trace for change,trace in packets(base,root,radius,move[3] is not None) if change==move)
    q=rebuild(base,route if isinstance(route,dict) else {root:route})
    ea.decompile_semantics(q)
    addresses,actual,exact=ea.solve_tier_exact(q,max_tier=8,time_limit=10)
    assert exact and actual==score
    ir=ea.emit_ir_from_ssa(q,addresses)
    assert ir==args.witness.read_text()
    assert ea.verify_and_score_ir(ir)==score
    screen=Screen(q,8)
    lower=[]
    for pref in screen.prefixes:
        price=np.diff(pref,axis=0)
        assert np.all(price>=0)
        if np.any(price[:,-1]):
            continue
        # Tiers above eight have zero price and weakly greater per-read cost.
        floors=(pref[screen.e]-pref[screen.b]+SCALE*screen.r[:,None]*screen.tier).min(axis=1)
        lower.append(int(floors.sum()-(price*(2*screen.tier-1)).sum()))
    assert lower and (max(lower)+SCALE-1)//SCALE==score
    print('all-tier rational lower bound',max(lower),'/',SCALE)
    roots,copies,uses=input_routes(q)
    for r in (28,29,30,31):
        if len(copies[r])!=2:
            continue
        values=[r]+[q.ops[i].dest for i in copies[r]]
        assert q.ops[copies[r][0]].srcs==(r,)
        assert q.ops[copies[r][1]].srcs==(values[1],)
        print('route',r,'copies',copies[r],'addresses',[addresses[v] for v in values],
              'product sources',[(i,values.index(q.ops[i].srcs[arg]), addresses[q.ops[i].dest])
                                 for i,arg in uses[r]])
        for i,arg in uses[r]:
            assert roots[q.ops[i].srcs[arg]]==r
            if i+1<len(q.ops) and q.ops[i].dest in q.ops[i+1].srcs:
                print('product/add',i,i+1,addresses[q.ops[i].dest],addresses[q.ops[i+1].dest])
    p,a=ea.parse_ir_to_ssa(Path('work/control.ir').read_text())
    print('frozen control charges',audit(p,a))
    print('candidate charges',audit(q,addresses))


if __name__=='__main__':
    main()

"""Replay the selected trace's physical score and all-tier rational bound."""
import argparse
import ast
from collections import Counter
import json
from pathlib import Path

import numpy as np

from joint import HERE, SCALE, Screen, analyze, compiled, ea
from pilot import routed


def replay(recipe):
    if recipe.name=='walk.recipe':
        i,g,expected=ast.literal_eval(recipe.read_text())
        base,_=ea.parse_ir_to_ssa((HERE/'relay_seed.ir').read_text())
        return [routed(base,((g,(i,)),),{})],expected
    source,changes,expected,_=ast.literal_eval(recipe.read_text())
    base,_=ea.parse_ir_to_ssa(Path(source).read_text())
    return compiled(base,changes),expected


def verify_dual(trace, cut_prices):
    n,birth,end,reads,_,_=ea.extract_liveness_and_cliques(trace)
    assert len(cut_prices)==len(trace.ops)+1
    tiers=len(cut_prices[0])
    assert all(len(row)==tiers and min(row)>=0 and row[-1]==0 for row in cut_prices)
    capacity_charge=sum(price*(2*t-1) for row in cut_prices for t,price in enumerate(row,1))
    floor=0
    for v in range(n):
        floors=[reads[v]*t*SCALE + sum(cut_prices[g][t-1] for g in range(birth[v],end[v]))
                for t in range(1,tiers+1)]
        # Tiers beyond the last represented zero-price tier have no lower read cost.
        floor+=min(floors)
    return floor-capacity_charge


def charges(trace,addresses):
    counts=Counter()
    for op in trace.ops:
        counts[op.code]+=sum(ea.addr_cost(addresses[v]) for v in op.srcs)
    counts['exit']=sum(ea.addr_cost(addresses[v]) for v in trace.outputs)
    return dict(counts)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--recipe',type=Path,default=HERE/'walk.recipe')
    parser.add_argument('--witness',type=Path,default=Path('candidate/best_4x4.ir'))
    parser.add_argument('--certificate',type=Path,default=HERE/'cut_prices.json')
    parser.add_argument('--regenerate',action='store_true')
    args=parser.parse_args()
    ir=args.witness.read_text()
    witness,addresses=ea.parse_ir_to_ssa(ir)
    replays,score=replay(args.recipe)
    assert any(tuple(p.ops)==tuple(witness.ops) and p.outputs==witness.outputs for p in replays)
    assert ea.verify_and_score_ir(ir)==score
    if args.regenerate:
        screen=Screen(witness,8)
        certs=[np.diff(p,axis=0).tolist() for p in screen.prefixes]
        cut_prices=max(certs,key=lambda c:verify_dual(witness,c))
        args.certificate.write_text(json.dumps(cut_prices)+'\n')
    else:
        cut_prices=json.loads(args.certificate.read_text())
    floor=verify_dual(witness,cut_prices)
    print('exact rational floor',floor,'/',SCALE)
    assert (floor+SCALE-1)//SCALE==score
    control,old=ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    print('control routes',analyze(control,old,(7,28,29,30,31)))
    print('selected routes',analyze(witness,addresses,(7,28,29,30,31)))
    print('control charges',charges(control,old))
    print('selected charges',charges(witness,addresses))

if __name__=='__main__':
    main()

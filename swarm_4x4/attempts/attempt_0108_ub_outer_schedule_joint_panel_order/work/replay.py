"""Replay the selected boundary interchange and independently check its IR."""
import argparse
from collections import Counter
import importlib.util
from pathlib import Path

from merge import W, ea, ops, base, groups, topological, released
from matmul import matmul

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--order',type=Path)
    p.add_argument('--out',type=Path,default=W/'replayed.ir')
    args=p.parse_args()
    if args.order:
        order=list(map(int,args.order.read_text().split()))
    else:
        panel=1
        left,right=groups[panel:panel+2]
        order=topological(left[0]-1,groups[panel+2][0]-1,right+left,'eager')
    assert sorted(order)==list(range(len(ops)))
    print('earlier inputs, zero-based',released(order))
    trace=ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order],base.outputs))
    peak = ea.extract_liveness_and_cliques(trace)[-1]
    # One tier of capacity at least peak can absorb every interval in that
    # tier or higher. Birth-order coloring then realizes the merged tier.
    unrestricted_cap = (peak + 2) // 2
    ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1,unrestricted_cap+1))
    print('peak live',peak)
    for tiers in (7,8,unrestricted_cap):
        placement,cost,exact=ea.solve_tier_exact(trace,max_tier=tiers,time_limit=10)
        assert placement and exact
        ir=ea.emit_ir_from_ssa(trace,placement)
        assert ea.verify_and_score_ir(ir)==cost
        print('tier cap',tiers,'optimum',cost)
        if tiers==7:
            args.out.write_text(ir)

    evaluator_path=W.parents[2]/'.locked_eval'/'evaluator.py'
    spec=importlib.util.spec_from_file_location('evaluator',evaluator_path)
    evaluator=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(evaluator)
    candidate = W.parent/'candidate'/'best_4x4.ir'
    for file in (W/'control.ir', W/'first_best.ir', args.out, candidate):
        ir=file.read_text()
        stats=evaluator.independent_verify_ir(ir)
        _,instructions,outputs=matmul._parse(ir)
        by_class=Counter()
        for code, operands in instructions:
            sources = operands if len(operands)==2 and code!='copy' else operands[1:]
            by_class[code]+=sum(ea.addr_cost(x) for x in sources)
        by_class['exit']=sum(ea.addr_cost(x) for x in outputs)
        assert sum(by_class.values())==stats['ub_score']
        print(file.name,stats,'read cost',dict(by_class))
        if file == candidate and args.order is None:
            assert file.read_text() == args.out.read_text()

if __name__=='__main__':
    main()

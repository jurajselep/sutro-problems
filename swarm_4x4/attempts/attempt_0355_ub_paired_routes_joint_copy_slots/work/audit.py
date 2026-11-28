"""Check semantic consumers, physical live intervals and cost for a selected exchange."""
from collections import Counter
from math import isqrt
from pathlib import Path
import argparse
import ast

from exchange import allocate, candidate, ea, graph, make_case


def intervals(p, loc, root):
    roots, uses = graph(p)
    _,birth,end,*_ = ea.extract_liveness_and_cliques(p)
    return [(op.dest,loc[op.dest],birth[op.dest],end[op.dest],
             [p.ops[v-32].code for v,_ in uses[op.dest] if v-32<len(p.ops)])
            for op in p.ops if op.code=='copy' and roots[op.dest]==root]


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('ir',type=Path)
    parser.add_argument('detail',type=Path)
    args=parser.parse_args()
    detail=ast.literal_eval(args.detail.read_text())
    a,b,root=detail['replicas']
    original=Path(detail['seed']).read_text()
    final=args.ir.read_text()
    seed,seedloc=ea.parse_ir_to_ssa(original)
    p,loc=ea.parse_ir_to_ssa(final)
    old = {row[0]:row for row in intervals(seed,seedloc,root)}
    new = intervals(p,loc,root)
    print('seed',detail['seed'],ea.verify_and_score_ir(original),'donor',old)
    print('candidate',ea.verify_and_score_ir(final),'donor',new)
    assert old[a][3]>old[b][2]
    assert len(new)+1==len(old)
    shorter = max(old[v][3]-old[v][2] for v in (a,b))
    assert any(end-start < shorter for _,_,start,end,_ in new)
    _,bs,es,*_ = ea.extract_liveness_and_cliques(p)
    old_sem=ea.decompile_semantics(seed)
    new_sem=ea.decompile_semantics(p)
    assert Counter((op.code,old_sem[op.dest]) for op in seed.ops if op.code!='copy') == Counter(
        (op.code,new_sem[op.dest]) for op in p.ops if op.code!='copy')
    assert [old_sem[v] for v in seed.outputs]==[new_sem[v] for v in p.outputs]
    case=next(c for c in make_case(Path(detail['seed']),any_cheap=True) if c[:3]==(a,b,root))
    slot=detail.get('slot',1)
    if slot!=1:
        donor_cuts=[v for v in case[4] if b<v<=max(case[3])][:3]
        case=(*case[:5],donor_cuts,*case[6:])
    edit=dict(detail.get('permutation',[]))
    order=detail.get('order',tuple(edit.get(v,v) for v in case[4]))
    tier=isqrt(slot-1)+1
    for proposed,eligible,raw,shrink,aligned in candidate(case,order,True,target_tier=tier):
        if proposed==p:
            break
    else:
        raise AssertionError('Selected trace did not reconstruct')
    values={op.dest:i for i,op in enumerate(raw,32)}
    _,uses=graph(p)
    assert {v for v,_ in uses[values[a]]}=={values[v] for v in case[3]}
    assert shrink==detail['shrink']
    assert aligned==detail.get('cuts',aligned)
    assert any(loc[v]==slot for v in eligible)
    peak=ea.extract_liveness_and_cliques(p)[-1]
    overflow=(peak+2)//2
    allocate.__globals__['TIER_CAPS_8']=tuple(2*t-1 for t in range(1,overflow+1))
    score=detail['score']
    for forced in ((), eligible):
        addr, optimum, exact=allocate(p,eligible=forced,eligible_tier=tier,cutoff=score+1,
                                      max_tier=overflow,time_limit=12)
        assert addr and exact and optimum==score
        print('exact minimum',optimum,'forced handoff',bool(forced),'overflow tier',overflow)
    cuts=detail.get('cuts',[])
    if cuts:
        occupants=[(v,bs[v],es[v],new_sem[v]) for v,addr in loc.items()
                   if addr==slot and any(bs[v]<g<=es[v] for g in cuts)]
        print('aligned cuts',cuts,'slot',slot,'occupants',occupants)
        assert occupants
    for name,prog,allocation in [('seed',seed,seedloc),('candidate',p,loc)]:
        breakdown=Counter()
        for op in prog.ops:
            breakdown[op.code]+=sum(isqrt(allocation[s]-1)+1 for s in op.srcs)
        breakdown['exit']=sum(isqrt(allocation[s]-1)+1 for s in prog.outputs)
        print(name,'cost breakdown',dict(breakdown))


if __name__=='__main__':
    main()

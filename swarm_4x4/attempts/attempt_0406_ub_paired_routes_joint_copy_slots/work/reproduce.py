"""Rebuild the chosen route, certify its fixed trace, and audit the read partition."""
import ast
from collections import Counter
from pathlib import Path
import numpy as np

from joint_shared_read import ea, input_routes, rebuild, Screen, SCALE, WORK


def signature(p):
    roots,_,_=input_routes(p)
    names=dict(enumerate(range(32)))
    arithmetic=[]
    for op in p.ops:
        if op.code=="copy":
            continue
        operands=tuple(names[roots.get(v,v)] for v in op.srcs)
        arithmetic.append((op.code,operands))
        names[op.dest]=31+len(arithmetic)
    return arithmetic,tuple(names[v] for v in p.outputs)


def charges(p,addresses):
    parts=Counter()
    for op in p.ops:
        parts[op.code]+=sum(ea.addr_cost(addresses[v]) for v in op.srcs)
    parts['exit']=sum(ea.addr_cost(addresses[v]) for v in p.outputs)
    return dict(parts)


def report_route(p,addr,root):
    _,copies,reads=input_routes(p)
    copy_indices=copies[root]
    nodes=[root,*[p.ops[i].dest for i in copy_indices]]
    for i,k in enumerate(copy_indices):
        assert p.ops[k].srcs==(nodes[i],)
    partition=[nodes.index(p.ops[i].srcs[k]) for i,k in reads[root]]
    print('root',root,'addresses',[addr[v] for v in nodes],
          'tiers',[ea.addr_cost(addr[v]) for v in nodes],
          'copies',copy_indices,'product indices',[i for i,_ in reads[root]],
          'partition',partition)
    return partition


def main():
    path,edits,expected=ast.literal_eval((WORK/'selected.recipe').read_text())
    root=29
    base,ba=ea.parse_ir_to_ssa(Path(path).read_text())
    q=rebuild(base,edits)
    proposed=(WORK.parent/'candidate/best_4x4.ir').read_text()
    assert tuple(q.ops)!=tuple(base.ops)
    assert signature(q)==signature(base)
    addr,cost,exact=ea.solve_tier_exact(q,max_tier=8,time_limit=15)
    assert exact and cost==expected and proposed==ea.emit_ir_from_ssa(q,addr)
    assert ea.verify_and_score_ir(proposed)==expected
    current,ca=ea.parse_ir_to_ssa((WORK/'control.ir').read_text())
    old=report_route(current,ca,root)
    assert old!=report_route(q,addr,root)
    for peer in edits:
        report_route(base,ba,peer)
        report_route(q,addr,peer)
    print('control charges',charges(current,ca))
    print('seed charges',charges(base,ba))
    print('candidate charges',charges(q,addr))
    screen=Screen(q,8)
    certified=[]
    for prefix in screen.prefixes:
        price=np.diff(prefix,axis=0)
        assert (price>=0).all()
        if np.any(price[:,-1]):
            continue
        floor=(prefix[screen.e]-prefix[screen.b]+SCALE*screen.r[:,None]*screen.tier).min(axis=1).sum()
        floor-=(price*(2*screen.tier-1)).sum()
        certified.append(int(floor))
    assert certified and (max(certified)+SCALE-1)//SCALE==expected
    print('integer capacity-price numerators',certified,'denominator',SCALE,
          'exact fixed-trace minimum',expected)


if __name__=='__main__':
    main()

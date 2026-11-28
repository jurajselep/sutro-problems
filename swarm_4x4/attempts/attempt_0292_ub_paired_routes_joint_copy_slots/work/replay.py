"""Reconstruct the selected contender and audit lifetimes and allocations."""
from ast import literal_eval
from pathlib import Path
import argparse
import sys

WORK=Path(__file__).resolve().parent
sys.path.insert(0,str(next(WORK.parents[1].glob('attempt_0119*/work'))))
from coalesce import ea, graph, valid
from force_slot import allocator

def main():
    p=argparse.ArgumentParser()
    p.add_argument('seed')
    p.add_argument('detail')
    p.add_argument('ir')
    p.add_argument('--repartition')
    args=p.parse_args()
    seed=Path(args.seed).read_text()
    result=Path(args.ir).read_text()
    detail=literal_eval(Path(args.detail).read_text())
    before, old_layout=ea.parse_ir_to_ssa(seed)
    after, new_layout=ea.parse_ir_to_ssa(result)
    a,b,source=detail['pair']
    order=detail['order']
    root,uses=graph(before)
    assert root[a]==root[b]==source
    consumers={v for v,k in uses[a]+uses[b]}-{a,b}
    first=min(order.index(v) for v in consumers)
    raw=[ea.SSAOp(before.ops[v-32].code,v,
                  tuple(a if s==b else s for s in before.ops[v-32].srcs)) for v in order]
    raw.insert(first,ea.SSAOp('copy',a,(source,)))
    all_consumers=consumers
    if args.repartition:
        step=literal_eval(Path(args.repartition).read_text())
        second=valid(raw,before.outputs)
        original_ids={op.dest:j for j,op in enumerate(raw,32)}
        changed=[ea.SSAOp(op.code,op.dest,tuple(step['changes'].get((op.dest,k),s)
                          for k,s in enumerate(op.srcs))) for op in second.ops]
        live=set(second.outputs)
        for op in reversed(changed):
            if op.dest in live:
                live.update(op.srcs)
        kept=[op for op in changed if op.dest in live]
        assert valid(kept,second.outputs)==after
        remap={op.dest:j for j,op in enumerate(kept,32)}
        detail['new']=step['merge']
        detail['cuts']=step['cuts']
        detail['occupants']=[(old,*next((i,l,h) for i,l,h in step['occupant']
                              if i==remap[original_ids[old]]))
                              for old,*_ in detail['occupants']]
        new={v:remap[i] for v,i in original_ids.items() if i in remap}
    else:
        assert valid(raw,before.outputs)==after
        new={op.dest:i for i,op in enumerate(raw,32)}
    assert ea.verify_and_score_ir(seed)==665
    score=ea.verify_and_score_ir(result)
    assert score==detail['score']
    _,oldb,olde,_,_,_=ea.extract_liveness_and_cliques(before)
    _,newb,newe,_,_,peak=ea.extract_liveness_and_cliques(after)
    target, addr, begin, end = detail['new']
    assert (new[a],new_layout[target],newb[target],newe[target])==(target,addr,begin,end)
    _,new_users=graph(after)
    assert set(v for v,k in new_users[target]) == {new[v] for v in all_consumers}
    assert oldb[a]<oldb[b]<olde[a]
    assert max(olde[a]-oldb[a],olde[b]-oldb[b]) > end-begin
    print('original',[(v,old_layout[v],oldb[v],olde[v]) for v in (a,b)])
    print('merged',target,addr,begin,end,'reads',sorted(consumers),'peak_live',peak)
    for old,new_id,l,h in detail['occupants']:
        assert new_layout[new_id]==1 and new[old]==new_id
        assert (newb[new_id],newe[new_id])==(l,h)
        released=set(range(oldb[a],olde[a])) & set(detail['cuts'])
        assert released and released.issubset(range(l,h))
        print('competitor',old,root[old],(oldb[old],olde[old]),'->',new_id,(l,h),
              'aligned cuts',detail['cuts'])
    tiers=(7,8,(peak+2)//2)
    # The last tier can hold the entire live clique, so higher tiers can be
    # recolored into that tier without increasing cost.
    ea.TIER_CAPS_8=tuple(2*t-1 for t in range(1,max(tiers)+1))
    solve=allocator(ea)
    for tier in tiers:
        for eligible in [(),tuple(new_id for old,new_id,l,h in detail['occupants'])]:
            address, optimum, exact=solve(after,eligible=eligible,max_tier=tier,
                                         cutoff=score+1,time_limit=10)
            assert address and exact and optimum==score
            print('exact score',optimum,'tiers',tier,'required occupant',bool(eligible))
    for label,pr,assignment in [('seed',before,old_layout),('selected',after,new_layout)]:
        section={name:sum(ea.addr_cost(assignment[s]) for op in pr.ops
                          if op.code==name for s in op.srcs) for name in ('mul','add','copy')}
        section['exit']=sum(ea.addr_cost(assignment[s]) for s in pr.outputs)
        print(label,section)
    pos={v:i for i,v in enumerate(order)}
    inversions=[(v,u) for i,v in enumerate(order) for u in order[i+1:] if v>u]
    sem=ea.decompile_semantics(before)
    print('moved across',[(x,y,sem[x],sem[y]) for x,y in inversions])
if __name__=='__main__':
    main()

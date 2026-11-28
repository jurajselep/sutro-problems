"""Replay the selected tree edit and compare the two physical A routes."""
from ast import literal_eval
from pathlib import Path

from packet import ATTEMPTS, WORK, allocate, ea
from exchange import graph, valid
from trees import schedules


def summarize(label,p,loc):
    cost = {
        code:sum(ea.addr_cost(loc[s]) for o in p.ops if o.code==code for s in o.srcs)
        for code in ('mul','add','copy')
    }
    cost['exit']=sum(ea.addr_cost(loc[s]) for s in p.outputs)
    print(label,cost,sum(cost.values()))
    return cost


def main():
    older = next(ATTEMPTS.glob('attempt_0255*/candidate/best_4x4.ir'))
    intermediate = next(ATTEMPTS.glob('attempt_0292*/candidate/best_4x4.ir'))
    detail=literal_eval((WORK/'selected_tree.txt').read_text())
    old,oldloc=ea.parse_ir_to_ssa(older.read_text())
    mid,_=ea.parse_ir_to_ssa(intermediate.read_text())
    path=WORK.parent/'candidate/best_4x4.ir'
    new,newloc=ea.parse_ir_to_ssa(path.read_text())
    raw=next(r for r,t,g in schedules(mid,detail['c']) if (t,g)==(detail['tree'],detail['gaps']))
    expect=valid(raw,mid.outputs)
    assert new==expect
    ids0=(118,119)
    _,b0,e0,*_=ea.extract_liveness_and_cliques(old)
    _,b1,e1,_,_,peak=ea.extract_liveness_and_cliques(new)
    old_sem=ea.decompile_semantics(old)
    new_sem=ea.decompile_semantics(new)
    root0,uses0=graph(old)
    root1,uses1=graph(new)
    v,l,h,addr=detail['donor']
    assert (b1[v],e1[v],newloc[v])==(l,h,addr)
    assert root0[118]==root0[119]==root1[v]==7
    assert b0[118]<b0[119]<e0[118] and oldloc[118]==1
    assert max(e0[a]-b0[a] for a in ids0)-(h-l)==detail['shrink']
    old_reads=sorted(old_sem[s] for a in ids0 for s,_ in uses0[a] if s not in ids0)
    new_reads=sorted(new_sem[s] for s,_ in uses1[v])
    assert old_reads==new_reads and len(new_reads)==4
    old_comp=123
    c,cl,ch,ca=detail['competitor']
    assert root0[old_comp]==root1[c]==11
    assert (b1[c],e1[c],newloc[c])==(cl,ch,ca) and ca==1
    assert b0[old_comp]>cl
    assert old_sem[117]==new_sem[c-1]==('C',3,15)
    assert all(b1[c]<g<=e1[c] for g in detail['aligned'])
    assert {new_sem[s] for s,_ in uses1[c]}=={old_sem[s] for s,_ in uses0[old_comp]}
    assert all(x.dest==v for x in new.ops if x.code=='copy' and root1[x.dest]==7)
    assert ea.verify_and_score_ir(older.read_text())==665
    assert ea.verify_and_score_ir(path.read_text())==detail['cost']
    print('original A[1,3]',[(oldloc[i],b0[i],e0[i]) for i in ids0])
    print('merged A[1,3]',(newloc[v],b1[v],e1[v]),'products',new_reads)
    print('A[2,3] address one interval', (b0[old_comp],e0[old_comp]),(cl,ch))
    print('handoff follows the C[0,3] final addition in both traces')
    summarize('seed',old,oldloc)
    summarize('candidate',new,newloc)
    tiers=(7,(peak+2)//2)
    ea.TIER_CAPS_8=tuple(2*i-1 for i in range(1,max(tiers)+1))
    allocate.__globals__["TIER_CAPS_8"]=ea.TIER_CAPS_8
    for n in tiers:
        for eligible in ((),(c,)):
            found,score,exact=allocate(new,max_tier=n,eligible=eligible,
                                      cutoff=detail['cost']+1,time_limit=8)
            assert found and exact and score==detail['cost'], (n,eligible,score,exact)
            print('exact fixed-trace score',score,'tiers',n,'required handoff',bool(eligible))


if __name__=='__main__':
    main()

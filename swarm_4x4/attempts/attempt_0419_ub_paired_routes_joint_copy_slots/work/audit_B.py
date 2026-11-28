"""Reconstruct the B[3,1] merge and audit the address-one handoff."""
from ast import literal_eval
from pathlib import Path

from packet import WORK, allocate, candidate, ea, make_case
from exchange import graph, valid
from trees import schedules
from audit_A import summarize


def main():
    packet=literal_eval((WORK/'packet.txt').read_text())
    detail=literal_eval((WORK/'selected_B.txt').read_text())
    seed=Path(packet['seed']).read_text()
    old,oldloc=ea.parse_ir_to_ssa(seed)
    a,b,root=packet['replicas']
    case=next(c for c in make_case(Path(packet['seed'])) if c[:3]==(a,b,root))
    mid,_,packet_raw,_,_=next(candidate(case,packet['order']))
    retreed=next(raw for raw,t,g in schedules(mid,detail['c'])
                 if (t,g)==(detail['tree'],detail['gaps']))
    expected=valid(retreed,mid.outputs)
    result=(WORK.parent/'candidate/best_4x4.ir').read_text()
    new,newloc=ea.parse_ir_to_ssa(result)
    assert new==expected
    assert ea.verify_and_score_ir(seed)==665
    assert ea.verify_and_score_ir(result)==detail['cost']
    old_sem=ea.decompile_semantics(old)
    new_sem=ea.decompile_semantics(new)
    old_roots,old_uses=graph(old)
    new_roots,new_uses=graph(new)
    _,old_b,old_e,*_=ea.extract_liveness_and_cliques(old)
    _,new_b,new_e,_,_,peak=ea.extract_liveness_and_cliques(new)
    donor,l,h,slot = detail['donor']
    comp,u,v,cheap = detail['competitor']
    assert (new_b[donor],new_e[donor],newloc[donor])==(l,h,slot)
    assert (new_b[comp],new_e[comp],newloc[comp])==(u,v,cheap)
    assert old_roots[a]==old_roots[b]==new_roots[donor]==29
    assert all(o.dest==donor for o in new.ops if o.code=='copy' and new_roots[o.dest]==29)
    assert oldloc[a]==1 and old_b[a]<old_b[b]<old_e[a]
    assert max(old_e[i]-old_b[i] for i in (a,b))-(h-l)==detail['shrink']
    old_read=sorted(old_sem[s] for i in (a,b) for s,_ in old_uses[i] if s not in (a,b))
    new_read=sorted(new_sem[s] for s,_ in new_uses[donor])
    assert old_read==new_read and len(new_read)==4
    # The C[3,1] product is the last reader of the shortened donor and
    # writes back to the same address after reading it.
    prev_comp=packet['hits'][0]
    prev_add=next(s for s,_ in old_uses[prev_comp])
    add=next(s for s,_ in new_uses[comp])
    assert old_sem[prev_comp]==new_sem[comp]==('C',13,8)
    assert old_sem[prev_add]==new_sem[add]==('C',13,15)
    assert oldloc[prev_comp]==2
    assert old_b[a] < old_b[prev_add] <= old_e[a]
    assert newloc[donor]==newloc[comp]==1 and h==u and v==u+1
    assert new_b[add]==v
    print('original B[3,1]',[(oldloc[i],old_b[i],old_e[i]) for i in (a,b)])
    print('merged B[3,1]',(slot,l,h),'product consumers',new_read)
    print('C[3,1] product', (oldloc[prev_comp],old_b[prev_comp],old_e[prev_comp]),
          '->',(cheap,u,v),'aligned before final addition')
    summarize('seed',old,oldloc)
    summarize('candidate',new,newloc)
    tiers=(7,(peak+2)//2)
    allocate.__globals__['TIER_CAPS_8']=tuple(2*i-1 for i in range(1,max(tiers)+1))
    for n in tiers:
        for eligible in ((),(comp,)):
            found,score,exact=allocate(new,max_tier=n,eligible=eligible,
                                        cutoff=detail['cost']+1,time_limit=8)
            assert found and exact and score==detail['cost']
            print('exact fixed-trace score',score,'tiers',n,'required handoff',bool(eligible))


if __name__=='__main__':
    main()

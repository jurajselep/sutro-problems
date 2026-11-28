"""Verify the actual overlap, consumer identities, released cut, and whole-trace cost."""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import sys

from bridge import allocate, ea, graph
from capture import differences
from dual import lifetimes


def charges(p,loc):
    result=Counter()
    for op in p.ops:
        result[op.code]+=sum(ea.addr_cost(loc[v]) for v in op.srcs)
    result['exit']=sum(ea.addr_cost(loc[v]) for v in p.outputs)
    return dict(result)


def audit(source,candidate,pair,score):
    p,old=ea.parse_ir_to_ssa(source.read_text())
    q,new=ea.parse_ir_to_ssa(candidate.read_text())
    rb,ub=graph(p)
    rq,uq=graph(q)
    b0,e0,_=lifetimes(p)
    b1,e1,_=lifetimes(q)
    s0,s1=map(ea.decompile_semantics,(p,q))
    a,b=pair
    root=rb[a]
    assert rb[b]==root and b0[b]<e0[a]
    assert old[a]==1
    d,= [op.dest for op in q.ops if op.code=='copy' and rq[op.dest]==root]
    assert 0<e1[d]-b1[d]<max(e0[v]-b0[v] for v in pair)
    reads0=sorted(s0[v] for x in pair for v,_ in ub[x] if v not in pair)
    reads1=sorted(s1[v] for v,_ in uq[d])
    assert reads0==reads1 and len(reads1)==4
    align=differences(p,q)
    hits=[(oldv,newv,old[oldv],new[newv],e0[oldv]-b0[oldv],e1[newv]-b1[newv],oldanchor,newanchor)
          for oldanchor,newanchor in align.items() if b0[a]<oldanchor-31<=e0[a]
          for oldv,newv in align.items() if old[oldv]>1 and new[newv]==1 and
          b1[newv]<newanchor-31<=e1[newv]]
    assert hits
    print('seed overlap',root,[(v,old[v],b0[v],e0[v]) for v in pair])
    print('merged copy',d,new[d],b1[d],e1[d],'consumers',reads1)
    print('aligned address-one competitors',[(s0[h[0]],s0[h[6]],h) for h in hits])
    print('seed and candidate charges',charges(p,old),charges(q,new))
    assert ea.verify_and_score_ir(source.read_text())==665
    assert ea.verify_and_score_ir(candidate.read_text())==score
    *_,peak=ea.extract_liveness_and_cliques(q)
    wide=(peak+2)//2
    allocate.__globals__['TIER_CAPS_8']=tuple(2*t-1 for t in range(1,wide+1))
    for tiers in (7,8,wide):
        for pins in ((),(hits[0][1],)):
            loc,cost,exact=allocate(q,max_tier=tiers,eligible=pins,cutoff=score+1,time_limit=8)
            print('fixed-trace allocation',tiers,pins,cost,exact)
            assert loc is not None and cost==score and exact


if __name__=='__main__':
    path=Path(sys.argv[1])
    data=literal_eval(Path(sys.argv[2]).read_text())
    audit(Path(data['seed']),path,data['pair'],int(sys.argv[3]))

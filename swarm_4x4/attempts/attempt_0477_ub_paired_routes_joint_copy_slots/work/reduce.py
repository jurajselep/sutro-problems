"""Reassociate reductions touching a coalesced donor's address-one exchange."""
import argparse
from ast import literal_eval
from collections import Counter
from itertools import product
from pathlib import Path
import random
import time

from bridge import WORK, allocate, ea, valid
from capture import donor_details
from dual import Replay, SCALE, lifetimes


def trees(p,sem,c,radius):
    rest=[op for op in p.ops if not (op.code=='add' and sem[op.dest][:2]==('C',c))]
    rest_pos={op.dest:i+1 for i,op in enumerate(rest)}
    add=[op.dest for op in p.ops if op.code=='add' and sem[op.dest][:2]==('C',c)]
    old_slots=[sum(op.dest<v for op in rest) for v in add]
    leaves=sorted((op.dest for op in p.ops if op.code=='mul' and sem[op.dest][:2]==('C',c)),key=lambda v:sem[v][2])
    if len(add)!=3 or len(leaves)!=4:
        return
    ids=leaves+add
    for i,tree in enumerate(ea.ALL_15_TREES):
        ops=[ea.SSAOp('add',v,(ids[l],ids[r])) for v,(l,r) in zip(add,tree)]
        p1,p2,p3=(old_slots[k] for k in range(3))
        choices=sorted({p1,p2,p3,*range(max(0,p3-radius),min(p3+radius,len(rest))+1)})
        def placements(remaining,placed,positions):
            if not remaining:
                yield placed
                return
            op,*tail=remaining
            start=max(positions[v] for v in op.srcs)
            candidates=sorted({start,min(len(rest),start+1),*choices})
            for gap in candidates:
                if gap>=start:
                    yield from placements(tail,placed+(gap,),{**positions} | {op.dest:gap})
        for gaps in placements(ops,(),rest_pos):
            yield (c,i,gaps),[(g,j+1,op) for j,(g,op) in enumerate(zip(gaps,ops))],set(add),rest


def run(a):
    desc=literal_eval(a.recipe.read_text())
    p,oldaddr,donor,span,anchors=donor_details(a.base,Path(desc['seed']),desc['pair'])
    sem=ea.decompile_semantics(p)
    comp=a.competitor
    birth,end,_=lifetimes(p)
    focus=tuple(x for x in anchors if birth[comp]<x-31<=end[comp])
    assert oldaddr[comp]==1 and focus
    outputs={sem[op.dest][1] for op in p.ops if donor in op.srcs}
    outputs.update(a.outputs)
    outputs.discard(sem[comp][1])
    rng=random.Random(477)
    menu=[item for c in sorted(outputs) for item in trees(p,sem,c,a.radius)]
    rng.shuffle(menu)
    print('menu',len(menu),'outputs',sorted(outputs),'donor',donor,'competitor',comp,'anchor',focus,flush=True)
    replay=Replay(p)
    best,rank=a.cap,None
    counts=Counter()
    seen=set()
    stop=time.monotonic()+a.seconds
    for edit,added,removed,rest in menu:
        if time.monotonic()>stop:
            break
        raw=[op for _,_,op in sorted(added+[(i+1,0,op) for i,op in enumerate(rest)])]
        q=valid(raw,p.outputs)
        if q is None or q==p:
            counts['invalid or same']+=1
            continue
        ids={op.dest:i for i,op in enumerate(raw,32)}
        b,e,r=lifetimes(q)
        d,c=ids[donor],ids[comp]
        if e[d]-b[d]>=span:
            counts['length']+=1
            continue
        if not any(b[c]<ids[x]-31<=e[c] for x in focus):
            counts['no handoff']+=1
            continue
        key=tuple(q.ops),q.outputs,c
        if key in seen:
            continue
        seen.add(key)
        if replay.bound(list(ids),b,e,r,(c,))>best*SCALE:
            counts['integer dual cutoff']+=1
            continue
        loc,score,exact=allocate(q,eligible=(c,),max_tier=8,cutoff=best+1,time_limit=.6)
        counts[('score',score,exact) if loc else 'cutoff' if score<10**9 else 'unknown']+=1
        rnk=e[d]-b[d]
        if loc is None or score==best and rank is not None and rnk>=rank:
            continue
        text=ea.emit_ir_from_ssa(q,loc)
        assert ea.verify_and_score_ir(text)==score
        (WORK/(a.label+'.ir')).write_text(text)
        info=dict(edit=edit,base=str(a.base),parent=str(a.recipe),donor=(d,loc[d],b[d],e[d]),
                  comp=(c,loc[c],b[c],e[c]),anchors=[ids[x] for x in focus],score=score,exact=exact)
        (WORK/(a.label+'.recipe')).write_text(repr(info)+'\n')
        print('witness',info,flush=True)
        best,rank=score,rnk
    print('summary',len(seen),dict(counts),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('base',type=Path)
    parser.add_argument('recipe',type=Path)
    parser.add_argument('label')
    parser.add_argument('--competitor',type=int,required=True)
    parser.add_argument('--outputs',nargs='*',type=int,default=[])
    parser.add_argument('--cap',type=int,default=665)
    parser.add_argument('--seconds',type=int,default=90)
    parser.add_argument('--radius',type=int,default=3)
    run(parser.parse_args())

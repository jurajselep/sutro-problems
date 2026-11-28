"""Test the B[3,0] handoff with the final two A[3,3] product reads."""
import argparse
from ast import literal_eval
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import random
import time

from bridge import WORK, allocate, ea, valid
from capture import donor_details
from dual import Replay, SCALE, lifetimes


def orders(program, key, ahead):
    bcopy,b3,p31,a31,p30,arow=key
    base={op.dest:op for op in program.ops}
    tail=[op.dest for op in program.ops if bcopy in op.srcs]
    for n in range(4):
        for early in permutations(tail,n):
            if early and p30 not in early:
                continue
            for add_adj in (False,True):
                removed={bcopy,*early}
                if add_adj:
                    removed.add(a31)
                order=[]
                for v in base:
                    if v in removed:
                        continue
                    order.append(v)
                    if v==(p31 if add_adj else a31):
                        if add_adj:
                            order.append(a31)
                        order.extend((bcopy,*early))
                i=order.index(p31)
                j=order.index(p30)
                if i>=j:
                    continue
                yield (early,add_adj,'no A capture'),[base[v] for v in order],None,(p31,)
                if not ahead:
                    continue
                for off,part in product(range(4),((p31,),(p30,),(p31,p30))):
                    first=min(order.index(v) for v in part)
                    gap=first-off
                    if gap<0:
                        continue
                    fresh=max(base)+1
                    raw=[ea.SSAOp(base[v].code,v,tuple(fresh if v in part and s==arow else s for s in base[v].srcs)) for v in order]
                    raw.insert(gap,ea.SSAOp('copy',fresh,(arow,)))
                    # If the first product uses the capture, try both cheap
                    # routes together so the product can read and overwrite it.
                    yield (early,add_adj,off,part),raw,fresh,(p31,)
                    if p31 in part:
                        yield (early,add_adj,off,part,'pin A also'),raw,fresh,(p31,fresh)


def run(a):
    desc=literal_eval(a.recipe.read_text())
    p,old,donor,span,anchors=donor_details(a.base,Path(desc['seed']),desc['pair'])
    sem=ea.decompile_semantics(p)
    key={}
    for op in p.ops:
        val=sem[op.dest]
        if op.code=='copy' and val==('B',3,0):
            key['bcopy']=op.dest
        if val in (('C',13,8),('C',13,15),('C',12,8)):
            key[val]=op.dest
    p31,p30=key[('C',13,8)],key[('C',12,8)]
    row,=set(p.ops[p31-32].srcs)&set(p.ops[p30-32].srcs)
    a31=key[('C',13,15)]
    print('setup',donor,span,anchors,p31,a31,p30,row,flush=True)
    assert a31 in anchors
    replay=Replay(p)
    seen=set()
    stats=Counter()
    best=a.cap
    best_rank=None
    stop=time.monotonic()+a.seconds
    jobs=list(orders(p,(key['bcopy'],donor,p31,a31,p30,row),a.ahead))
    random.Random(477).shuffle(jobs)
    for edit,raw,fresh,pin in jobs:
        if time.monotonic()>stop:
            break
        q=valid(raw,p.outputs)
        if q is None:
            stats['dependency']+=1
            continue
        ids={op.dest:i for i,op in enumerate(raw,32)}
        b,e,rd=lifetimes(q)
        d,c=ids[donor],ids[p31]
        if e[d]-b[d]>=span:
            stats['length']+=1
            continue
        if not b[c]<ids[a31]-31<=e[c]:
            stats['no handoff']+=1
            continue
        pins=tuple(ids[v] for v in pin)
        key2=(tuple(q.ops),q.outputs,pins)
        if key2 in seen:
            continue
        seen.add(key2)
        if replay.bound(list(ids),b,e,rd,(c,))>best*SCALE:
            stats['integer dual cutoff']+=1
            continue
        if len(pins)>1:
            from pin import allocate as all_pinned
            loc,score,exact=all_pinned(q,pins,best)
        else:
            loc,score,exact=allocate(q,eligible=(c,),cutoff=best+1,max_tier=8,time_limit=.65)
        stats[('score',score,exact) if loc else 'cutoff' if score<10**9 else 'unknown']+=1
        rank=(fresh is None,-len(edit[0]),e[d]-b[d])
        if loc is None or score==best and best_rank is not None and rank>=best_rank:
            continue
        text=ea.emit_ir_from_ssa(q,loc)
        assert ea.verify_and_score_ir(text)==score
        recipe=dict(edit=edit,score=score,merged=(d,loc[d],b[d],e[d]),comp=(c,loc[c],b[c],e[c]),
                    capture=None if fresh is None else (ids[fresh],loc[ids[fresh]],b[ids[fresh]],e[ids[fresh]]),
                    anchor=ids[a31],exact=exact)
        (WORK/(a.label+'.ir')).write_text(text)
        (WORK/(a.label+'.recipe')).write_text(repr(recipe)+'\n')
        print('witness',recipe,flush=True)
        best,best_rank=score,rank
    print('summary',len(jobs),len(seen),dict(stats),flush=True)


if __name__=='__main__':
    import sys
    sys.path.append(str(next(WORK.parents[1].glob('attempt_0467*/work'))))
    cli=argparse.ArgumentParser()
    cli.add_argument('base',type=Path)
    cli.add_argument('recipe',type=Path)
    cli.add_argument('label')
    cli.add_argument('--ahead',action='store_true')
    cli.add_argument('--cap',type=int,default=665)
    cli.add_argument('--seconds',type=int,default=60)
    run(cli.parse_args())

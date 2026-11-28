"""Spend a donor's released cut on a competing capture with a selected read set."""
import argparse
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import random
import time

from bridge import WORK, allocate, ea, graph, make_trial, valid
from dual import Replay, SCALE, lifetimes


def differences(source, target):
    def keys(p):
        sem=ea.decompile_semantics(p)
        # Noncopy statements each build a distinct partial in these sources.
        return {sem[op.dest]:op.dest for op in p.ops if op.code!='copy'}
    old,new=keys(source),keys(target)
    return {v:new[k] for k,v in old.items() if k in new}


def donor_details(path, source, pair):
    prior, old_addr=ea.parse_ir_to_ssa(source.read_text())
    trace, addr=ea.parse_ir_to_ssa(path.read_text())
    roots,_=graph(prior)
    current,_=graph(trace)
    a,d=pair
    cheap=next(v for v in pair if old_addr[v]==1)
    birth,end,_=lifetimes(prior)
    span=max(end[v]-birth[v] for v in pair)
    align=differences(prior,trace)
    anchors=tuple(new for old,new in align.items() if birth[cheap]<old-31<=end[cheap])
    donor,= (o.dest for o in trace.ops if o.code=='copy' and current[o.dest]==roots[a])
    assert anchors
    return trace,addr,donor,span,anchors


def menus(p,addr,donor,anchors,mode):
    roots,users=graph(p)
    nodes={o.dest:o for o in p.ops}
    order=tuple(nodes)
    last=max(order)+1
    active = {v for cut in anchors for op in p.ops[max(0,cut-44):cut-21] for v in op.srcs}
    if mode=='retime':
        for v in sorted(active):
            if v==donor or v<32 or nodes[v].code!='copy':
                continue
            upstream=nodes[v].srcs[0]
            read=[s for s,_ in users[v] if s<last]
            if len(read)!=len(users[v]) or not read:
                continue
            # Move this acquisition through the released boundary, optionally
            # leaving some of its consumers with the original source.
            other=[s for s,_ in users[upstream] if s<last and s!=v and nodes[s].code!='copy']
            destinations=tuple(sorted(set(read+other)))
            for anchor in sorted({g for cut in anchors for g in range(cut-5,cut+1)}):
                if anchor not in nodes or anchor==v:
                    continue
                possible=[x for x in destinations if x>=anchor]
                for n in range(1,len(possible)+1):
                    for selected in combinations(possible,n):
                        if selected==tuple(read) and anchor in (v,v+1):
                            continue
                        patch=[]
                        for op in p.ops:
                            if op.dest==anchor:
                                patch.append(nodes[v])
                            if op.dest==v:
                                continue
                            new_src=tuple(v if s in (upstream,v) and op.dest in selected
                                          else upstream if s==v else s for s in op.srcs)
                            patch.append(ea.SSAOp(op.code,op.dest,new_src))
                        yield ('retime',v,anchor,selected), patch, (v,)
        return
    for v in sorted(active):
        if roots[v]==roots[donor] or addr[v]==1:
            continue
        for anchor in sorted({g for cut in anchors for g in range(cut-4,cut+1)}):
            if anchor not in nodes or anchor<=v:
                continue
            read=tuple(dict.fromkeys(s for s,_ in users[v] if anchor<=s<min(anchor+18,last)))
            for n in range(1,len(read)+1):
                for selected in combinations(read,n):
                    patch=[]
                    for op in p.ops:
                        if op.dest==anchor:
                            patch.append(ea.SSAOp('copy',last,(v,)))
                        new_src=tuple(last if s==v and op.dest in selected else s for s in op.srcs)
                        patch.append(ea.SSAOp(op.code,op.dest,new_src))
                    yield ('capture',v,anchor,selected), patch, (last,)


def main(args):
    recipe=literal_eval(args.recipe.read_text())
    p,addr,donor,span,anchors=donor_details(args.base,Path(recipe['seed']),recipe['pair'])
    print(args.base, 'score',ea.verify_and_score_ir(args.base.read_text()),'donor',donor,'old max span',span,'anchors',anchors,flush=True)
    stats=Counter()
    replay=Replay(p)
    jobs=list(menus(p,addr,donor,anchors,args.mode))
    random.Random(477).shuffle(jobs)
    print('menu',len(jobs),flush=True)
    best,selected=args.cap,False
    stop=time.monotonic()+args.seconds
    seen=set()
    for recipe,raw,comp in jobs:
        if time.monotonic()>stop:
            break
        q=valid(raw,p.outputs)
        if q is None:
            stats['dependency']+=1
            continue
        ids={op.dest:i for i,op in enumerate(raw,32)}
        birth,end,reads=lifetimes(q)
        d=ids[donor]
        if end[d]-birth[d]>=span:
            stats['length']+=1
            continue
        eligible=tuple(ids[x] for x in comp if any(birth[ids[x]]<ids[a]-31<=end[ids[x]] for a in anchors))
        if not eligible:
            stats['no handoff']+=1
            continue
        key=(tuple(q.ops),q.outputs,eligible)
        if key in seen:
            continue
        seen.add(key)
        if replay.bound(list(ids),birth,end,reads,eligible)>best*SCALE:
            stats['integer dual cutoff']+=1
            continue
        loc,score,exact=allocate(q,eligible=eligible,max_tier=8,cutoff=best+1,time_limit=.65)
        stats[('score',score,exact) if loc else 'cutoff' if score<10**9 else 'unknown']+=1
        if loc is None or score==best and selected:
            continue
        text=ea.emit_ir_from_ssa(q,loc)
        assert ea.verify_and_score_ir(text)==score
        (WORK/(args.label+'.ir')).write_text(text)
        detail=dict(change=recipe,donor=(d,loc[d],birth[d],end[d]),hits=[(x,loc[x],birth[x],end[x]) for x in eligible if loc[x]==1],
                    aligned=[(a,ids[a]-31) for a in anchors],score=score,exact=exact)
        (WORK/(args.label+'.recipe')).write_text(repr(detail)+'\n')
        print('witness',detail,flush=True)
        best,selected=score,True
    print('summary',len(seen),dict(stats),flush=True)


if __name__=='__main__':
    c=argparse.ArgumentParser()
    c.add_argument('base',type=Path)
    c.add_argument('recipe',type=Path)
    c.add_argument('label')
    c.add_argument('--mode',choices=['capture','retime'],default='capture')
    c.add_argument('--cap',type=int,default=666)
    c.add_argument('--seconds',type=int,default=70)
    main(c.parse_args())

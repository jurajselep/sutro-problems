"""Couple donor placement to A[2,3] backup and B[3,3] read routing."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
import random
import time

from packet import WORK, allocate, ea
from exchange import valid
from paired_trees import SCALE, bound, price


def choices(p):
    donor, comp, a_backup = 124,119,120
    b_primary,b_backup=114,115
    b_reads=tuple(o.dest for o in p.ops if o.code=='mul' and
                  {b_primary,b_backup}.intersection(o.srcs))
    a_reads=tuple(o.dest for o in p.ops if o.code=='mul' and
                  {comp,a_backup}.intersection(o.srcs))
    assert (len(b_reads),len(a_reads))==(4,4)
    assert b_reads[0]==116 and a_reads[0]==121
    b_modes=[]
    for source in (31,b_primary):
        for partition in product((31,b_primary,b_backup),repeat=4):
            if b_backup not in partition or (source!=b_primary and b_primary not in partition):
                continue
            first=min(v for v,s in zip(b_reads,partition) if s==b_backup)
            if first > 129:
                continue
            for gap in range(b_primary+1,first+1):
                b_modes.append((source,partition,gap))
    a_modes=[]
    for rest in product((11,a_backup),repeat=3):
        if a_backup not in rest:
            continue
        part=(comp,*rest)
        first=min(v for v,s in zip(a_reads,part) if s==a_backup)
        for gap in sorted({120,121,122,min(first,125),min(first,129),first}):
            a_modes.append((part,gap))
    return b_reads,a_reads,b_modes,a_modes


def rewrite(p,b_reads,a_reads,b,a,merge_before):
    b_source,b_part,b_gap=b
    a_part,a_gap=a
    subs={}
    for reads,part,group in ((b_reads,b_part,(114,115)),(a_reads,a_part,(119,120))):
        for op,source in zip(reads,part):
            subs.setdefault(op,{}).update(dict.fromkeys(group,source))
    move={x:p.ops[x-32] for x in (115,120,124)}
    move[115]=ea.SSAOp('copy',115,(b_source,))
    inserts={}
    for v,gap in ((115,b_gap),(120,a_gap),(124,merge_before)):
        while gap in move:
            gap+=1
        inserts.setdefault(gap,[]).append(move[v])
    raw=[]
    for o in p.ops:
        raw.extend(inserts.get(o.dest,()))
        if o.dest in move:
            continue
        if o.dest in subs:
            replacements=subs[o.dest]
            o=ea.SSAOp(o.code,o.dest,tuple(replacements.get(x,x) for x in o.srcs))
        raw.append(o)
    return raw


def run():
    ap=ArgumentParser()
    ap.add_argument('--seconds',type=int,default=115)
    ap.add_argument('--cap',type=int,default=664)
    args=ap.parse_args()
    p,layout=ea.parse_ir_to_ssa((WORK/'pair_base.ir').read_text())
    rents,fixed,obj=price(p,119)
    print('seed LP',obj,flush=True)
    b_reads,a_reads,bopts,aopts=choices(p)
    print('routes',b_reads,a_reads,len(bopts),len(aopts),flush=True)
    trials=list(product(bopts,aopts,range(117,126)))
    random.Random(419).shuffle(trials)
    counts=Counter()
    end=time.monotonic()+args.seconds
    seen=set()
    best=args.cap
    for b,a,merge in trials:
        if time.monotonic()>end:
            break
        counts['trials']+=1
        raw=rewrite(p,b_reads,a_reads,b,a,merge)
        data=bound(raw,p.outputs,119,rents,fixed,False)
        if data is None:
            counts['dependency']+=1
            continue
        lb,pos,last=data
        if pos[119]!=pos[118]+1 or last[119]-pos[119]<2 or last[124]-pos[124]>=47:
            counts['handoff']+=1
            continue
        if lb>best*SCALE or bound(raw,p.outputs,119,rents,fixed,True)[0]>best*SCALE:
            counts['dual cutoff']+=1
            continue
        q=valid(raw,p.outputs)
        comp=int(pos[119]+31)
        key=(tuple(q.ops),comp)
        if key in seen:
            continue
        seen.add(key)
        addr,cost,exact=allocate(q,eligible=(comp,),cutoff=best+1,max_tier=8,time_limit=.4)
        counts[cost if addr else ('cutoff' if cost<10**9 else 'unknown')]+=1
        if addr is None:
            continue
        ir=ea.emit_ir_from_ssa(q,addr)
        assert ea.verify_and_score_ir(ir)==cost and addr[comp]==1
        print('witness',b,a,merge,cost,exact,flush=True)
        (WORK/f'coupled_{cost}.ir').write_text(ir)
        (WORK/f'coupled_{cost}.txt').write_text(repr((b,a,merge,cost,exact))+'\n')
        best=cost-1
    print('finish',dict(counts),flush=True)

if __name__=='__main__':
    run()

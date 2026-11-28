"""Retree outputs fed by the coalesced donor or competing address-one value."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
import random
import time

from packet import ATTEMPTS, WORK, allocate, ea
from exchange import valid


def schedules(p, c, only_fixed=False):
    sem = ea.decompile_semantics(p)
    target = [o for o in p.ops if sem[o.dest][0:2]==('C',c)]
    leaves = sorted((o.dest for o in target if o.code=='mul'),key=lambda v:sem[v][2])
    add_ids = tuple(o.dest for o in target if o.code=='add')
    if len(leaves)!=4 or len(add_ids)!=3:
        return
    rem = {v for v in add_ids}
    rest = [o for o in p.ops if o.dest not in rem]
    fixed = {o.dest:i+1 for i,o in enumerate(rest)}
    anchors = tuple(sum(o.dest<v for o in rest) for v in add_ids)
    for tree_no,tree in enumerate(ea.ALL_15_TREES):
        ids = leaves + list(add_ids)
        adds = [ea.SSAOp('add',d,(ids[s],ids[t])) for d,(s,t) in zip(add_ids,tree)]
        def placements(depth,chosen,pos):
            if depth==3:
                yield tuple(chosen)
                return
            op=adds[depth]
            earliest=max(pos[v] for v in op.srcs)
            orig=anchors[depth]
            slots={orig} if only_fixed else {
                earliest,max(earliest,orig),max(earliest,orig-1),max(earliest,orig+1),
                min(len(rest),earliest+1),min(len(rest),earliest+2)
            }
            for gap in sorted(slots):
                if earliest<=gap<=len(rest):
                    yield from placements(depth+1,[*chosen,gap],{**pos,op.dest:gap})
        for slots in placements(0,[],fixed):
            timeline = [(i+1,0,o) for i,o in enumerate(rest)]
            timeline.extend((g,j+1,o) for j,(g,o) in enumerate(zip(slots,adds)))
            raw = [o for _,_,o in sorted(timeline)]
            yield raw,tree_no,slots


def run():
    ap = ArgumentParser()
    ap.add_argument('mode',choices=['A','B'])
    ap.add_argument('--seconds',type=float,default=120)
    ap.add_argument('--fixed',action='store_true')
    ap.add_argument('--cap',type=int)
    args=ap.parse_args()
    if args.mode=='A':
        origin = next(ATTEMPTS.glob('attempt_0292*/candidate/best_4x4.ir'))
        donor,competitor,old_span = 123,118,47
        watch = (119,120)  # competing capture's two original overlapping-copy cuts
        cap=665
    else:
        origin = WORK/'packet.ir'
        donor,competitor,old_span = 144,148,9
        watch=(149,)
        cap=666
    ir = origin.read_text()
    p,oldloc = ea.parse_ir_to_ssa(ir)
    _,oldbirth,oldend,*_=ea.extract_liveness_and_cliques(p)
    if args.mode=='B':
        from ast import literal_eval
        detail=literal_eval((WORK/'packet.txt').read_text())
        seed=Path(detail['seed'])
        from packet import make_case,candidate
        case=next(c for c in make_case(seed) if c[:3]==detail['replicas'])
        q,eligible,raw,_,cuts=next(candidate(case,detail['order']))
        assert p == q
        ids={o.dest:i for i,o in enumerate(raw,32)}
        donor=ids[case[0]]
        competitor=ids[detail['hits'][0]]
        watch=tuple(g+31 for g in cuts if oldbirth[competitor]<g<=oldend[competitor])
    assert oldloc[competitor]==1 and oldend[donor]-oldbirth[donor]<old_span
    assert all(oldbirth[competitor]<v-31<=oldend[competitor] for v in watch)
    sem=ea.decompile_semantics(p)
    donor_outputs = {sem[o.dest][1] for o in p.ops if donor in o.srcs}
    competitor_outputs = {sem[o.dest][1] for o in p.ops if competitor in o.srcs and o.code in ('mul','add')}
    local_outputs = {sem[o.dest][1] for o in p.ops if o.code=='mul' and
                     abs(o.dest-competitor)<=16}
    cs = sorted(donor_outputs | competitor_outputs | local_outputs)
    print('setup',origin,donor,competitor,watch,cs,flush=True)
    menu = [(c,raw,t,g) for c in cs for raw,t,g in schedules(p,c,args.fixed)]
    print('menu',len(menu),flush=True)
    random.Random(419).shuffle(menu)
    counts=Counter()
    best=(args.cap or cap,0)
    stop=time.monotonic()+args.seconds
    seen=set()
    for c,raw,t,g in menu:
        if time.monotonic()>stop:
            break
        q=valid(raw,p.outputs)
        counts['attempted']+=1
        if q is None or q==p:
            continue
        ids={o.dest:i for i,o in enumerate(raw,32)}
        new_donor=ids[donor]
        new_comp=ids[competitor]
        _,begin,end,*_=ea.extract_liveness_and_cliques(q)
        shrink=old_span-(end[new_donor]-begin[new_donor])
        if shrink<=0 or not all(begin[new_comp]<ids[w]-31<=end[new_comp] for w in watch):
            continue
        key=tuple(q.ops),new_comp
        if key in seen:
            continue
        seen.add(key)
        addr,score,exact=allocate(q,eligible=(new_comp,),cutoff=best[0]+1,time_limit=.4)
        counts[score if addr else ('cutoff' if score<10**9 else 'unknown')]+=1
        if addr is None or (score,-shrink)>=best:
            continue
        best=score,-shrink
        s=ea.emit_ir_from_ssa(q,addr)
        assert ea.verify_and_score_ir(s)==score and addr[new_comp]==1
        desc=dict(cost=score,c=c,tree=t,gaps=g,shrink=shrink,exact=exact,
                  donor=(new_donor,begin[new_donor],end[new_donor],addr[new_donor]),
                  competitor=(new_comp,begin[new_comp],end[new_comp],addr[new_comp]),
                  aligned=[ids[w]-31 for w in watch])
        print(desc,flush=True)
        name=f'trees_{args.mode}'
        (WORK/(name+'.ir')).write_text(s)
        (WORK/(name+'.txt')).write_text(repr(desc)+'\n')
    print('finish',dict(counts),flush=True)

if __name__=='__main__':
    run()

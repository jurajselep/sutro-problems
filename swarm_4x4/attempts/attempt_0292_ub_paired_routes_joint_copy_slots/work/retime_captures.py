"""Enumerate capture times jointly after choosing an arithmetic packet order."""
import argparse
from ast import literal_eval
from collections import Counter
from itertools import product
from pathlib import Path
import sys
import time

WORK=Path(__file__).resolve().parent
sys.path.insert(0,str(next(WORK.parents[1].glob('attempt_0119*/work'))))
from coalesce import ea, graph, valid
from force_slot import allocator

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('path')
    parser.add_argument('detail')
    parser.add_argument('--seconds',type=float,default=125)
    parser.add_argument('--radius',type=int,default=15)
    args=parser.parse_args()
    base,loc=ea.parse_ir_to_ssa(Path(args.path).read_text())
    detail=literal_eval(Path(args.detail).read_text())
    allocator_fn=allocator(ea)
    roots, uses=graph(base)
    capture,_,_,_=detail['new']
    original_max=max(e-b for _,b,e in detail['old'])
    _,opponent,_,_=detail['occupants'][0]
    nodes={op.dest:op for op in base.ops}
    full_order=list(nodes)
    # Use the pre-window arithmetic instruction as a stable landmark.
    pred=detail['cuts'][0]+31
    around=set(detail['cuts'])
    packets=[v for v in full_order if nodes[v].code=='copy'
             and (min(abs(v-cut-31) for cut in around)<=args.radius
                  or roots[v]==roots[opponent])]
    partners=sorted(packets,key=lambda v:(v!=capture,abs(v-opponent),v))
    stats=Counter()
    seen=set()
    best=665
    start=time.monotonic()
    for partner in partners:
        if partner==opponent or roots[partner]==roots[opponent]:
            continue
        stay=[v for v in full_order if v not in {partner,opponent}]
        idx={v:j for j,v in enumerate(stay)}
        intervals={}
        for v in [partner,opponent]:
            lower=max(idx.get(s,-1)+1 for s in nodes[v].srcs)
            upper=min((idx.get(q,len(stay)) for q,k in uses[v]),default=len(stay))
            middle=full_order.index(v)
            intervals[v]=range(max(lower,middle-args.radius,0),min(upper,middle+args.radius,len(stay))+1)
        for g,h in product(intervals[opponent],intervals[partner]):
            for tie in range(2 if g==h else 1):
                if time.monotonic()-start>=args.seconds:
                    print('timeout',dict(stats),flush=True)
                    return
                merged=sorted(((g,tie,opponent),(h,1-tie,partner)))
                order=stay[:]
                for gap,_,v in reversed(merged):
                    order.insert(gap,v)
                q=valid([nodes[v] for v in order],base.outputs)
                if q is None:
                    stats['dependency']+=1
                    continue
                mapping={v:j for j,v in enumerate(order,32)}
                _,birth,end,*_=ea.extract_liveness_and_cliques(q)
                m=mapping[capture]
                if end[m]-birth[m]>=original_max:
                    stats['long']+=1
                    continue
                first=mapping[pred]-31
                last=next(j for j in range(first,len(order)) if nodes[order[j]].code!='copy')+1
                target=mapping[opponent]
                if not any(birth[target]<=cut<end[target] for cut in range(first,last)):
                    stats['missed slot']+=1
                    continue
                key=(tuple(q.ops),target)
                if key in seen:
                    stats['duplicate']+=1
                    continue
                seen.add(key)
                location,score,exact=allocator_fn(q,eligible=(target,),cutoff=best+1,
                                                  max_tier=8,time_limit=.65)
                if not location:
                    stats['bound',score]+=1
                    continue
                stats['exact' if exact else 'feasible',score]+=1
                if score<best:
                    best=score
                    ir=ea.emit_ir_from_ssa(q,location)
                    assert ea.verify_and_score_ir(ir)==score
                    (WORK/'retime_best.ir').write_text(ir)
                    print('witness',score,g,h,partner,roots[partner],m,target,(first,last),flush=True)
    print('finish',dict(stats),flush=True)

if __name__=='__main__':
    main()

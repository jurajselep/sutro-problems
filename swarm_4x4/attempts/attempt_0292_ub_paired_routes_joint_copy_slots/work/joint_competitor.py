"""Vary both A[2,3] captures together with their four consumers."""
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
    parser.add_argument('ir')
    parser.add_argument('detail')
    parser.add_argument('--seconds',type=float,default=115)
    args=parser.parse_args()
    ir=Path(args.ir).read_text()
    assert ea.verify_and_score_ir(ir)==665
    base, layout = ea.parse_ir_to_ssa(ir)
    detail=literal_eval(Path(args.detail).read_text())
    alloc=allocator(ea)
    _,primary,_,_=detail['occupants'][0]
    roots,uses=graph(base)
    value=roots[primary]
    capture,_,_,_=detail['new']
    oldspan=max(h-l for _,l,h in detail['old'])
    copies=[op.dest for op in base.ops if op.code=='copy' and roots[op.dest]==value]
    assert len(copies)==2 and copies[0]==primary
    a,b=copies
    core=[op for op in base.ops if op.dest not in copies]
    slots=[(op.dest,k) for op in core for k,s in enumerate(op.srcs) if roots[s]==value]
    pred=detail['cuts'][0]+31
    pred_idx=next(i for i,op in enumerate(core) if op.dest==pred)
    arithmetic=next(i for i in range(pred_idx+1,len(core)) if core[i].code!='copy')
    read_index={op.dest:i for i,op in enumerate(core)}
    before=time.monotonic()
    seen=set()
    stats=Counter()
    best=665
    for first in range(max(0,pred_idx-2),arithmetic+1):
        for second in range(first,min(len(core),a-32+14)+1):
            menus=[tuple([value] + ([a] if read_index[v]>=first else [])
                                 + ([b] if read_index[v]>=second else []))
                   for v,k in slots]
            for new_reads in product(*menus):
                if a not in new_reads:
                    continue
                for parent in [value,a] if b in new_reads else [None]:
                    if time.monotonic()-before>=args.seconds:
                        print('timeout',dict(stats),flush=True)
                        return
                    selected=dict(zip(slots,new_reads))
                    edited=[ea.SSAOp(op.code,op.dest,tuple(selected.get((op.dest,k),s)
                            for k,s in enumerate(op.srcs))) for op in core]
                    if parent is not None:
                        edited.insert(second,ea.SSAOp('copy',b,(parent,)))
                    edited.insert(first,ea.SSAOp('copy',a,(value,)))
                    q=valid(edited,base.outputs)
                    if q is None or len(q.ops)!=len(edited):
                        stats['dependency']+=1
                        continue
                    mapping={op.dest:i for i,op in enumerate(edited,32)}
                    pos,tail=mapping[a],mapping[capture]
                    _,birth,end,*_=ea.extract_liveness_and_cliques(q)
                    if end[tail]-birth[tail]>=oldspan:
                        continue
                    pre=mapping[pred]-31
                    next_arith=next(j for j in range(pre,len(edited)) if edited[j].code!='copy')+1
                    if not any(birth[pos]<=cut<end[pos] for cut in range(pre,next_arith)):
                        stats['missed slot']+=1
                        continue
                    key=(tuple(q.ops),pos)
                    if key in seen:
                        continue
                    seen.add(key)
                    layout,score,exact=alloc(q,eligible=(pos,),cutoff=best+1,max_tier=8,time_limit=.6)
                    if not layout:
                        stats['bound',score]+=1
                        continue
                    stats['exact' if exact else 'feasible',score]+=1
                    if score<best:
                        best=score
                        candidate=ea.emit_ir_from_ssa(q,layout)
                        assert ea.verify_and_score_ir(candidate)==score
                        print('witness',score,first,second,new_reads,parent,(pre,next_arith),
                              (birth[tail],end[tail]),(birth[pos],end[pos]),flush=True)
                        (WORK/'joint_competitor_best.ir').write_text(candidate)
    print('finish',dict(stats),flush=True)
if __name__=='__main__':
    main()

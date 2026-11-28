"""Enumerate ordered triples at the first relay product, with a preserved second handoff."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import random
import sys
import time

import numpy as np

from joint import HERE, SCALE, Screen, analyze, ea, input_routes

sys.path.insert(0, str(next(HERE.parents[1].glob("attempt_0467*/work"))))
from pin import allocate


def schedule(program, head, gap, packet, edits, prices):
    moving = set(head) | set(packet)
    ops, kept = [], []
    available = set(range(32))
    for i, op in enumerate(program.ops):
        if i == gap:
            order = packet + head
        else:
            order = ()
        if i not in moving:
            kept.append((i,len(ops)+len(order)))
            order += (i,)
        for index in order:
            item = program.ops[index] if index != i else op
            srcs = tuple(edits.get((index,j),s) for j,s in enumerate(item.srcs))
            if any(s not in available for s in srcs):
                return
            ops.append(ea.SSAOp(item.code,item.dest,srcs))
            available.add(item.dest)
    if len(ops)!=len(program.ops):
        return
    trace=ea.canonicalize_ssa(ea.SSAProgram(ops,program.outputs))
    old,new=np.asarray(kept).T
    translated=np.zeros((len(prices),len(ops)+1,8),dtype=np.int64)
    translated[:,new]=prices[:,old]
    translated[:,-1]=prices[:,-1]
    return trace,translated


def floor(trace, prices):
    n=len(trace.ops)+32
    birth=np.zeros(n,dtype=np.int64)
    end=np.zeros(n,dtype=np.int64)
    reads=np.zeros(n,dtype=np.int64)
    for step,op in enumerate(trace.ops,start=1):
        birth[op.dest]=end[op.dest]=step
        for v in op.srcs:
            end[v]=step
            reads[v]+=1
    end[list(trace.outputs)]=len(trace.ops)+1
    reads[list(trace.outputs)]+=1
    pref=np.concatenate((np.zeros((len(prices),1,8),dtype=np.int64),prices.cumsum(axis=1)),axis=1)
    tiers=np.arange(1,9)
    minima=(pref[:,end]-pref[:,birth]+reads[:,None]*tiers*SCALE).min(axis=-1)
    return int((minima.sum(axis=-1)-(prices*(2*tiers-1)).sum(axis=(1,2))).max())


def handoff(trace, root):
    _, copies, uses=input_routes(trace)
    relay=trace.ops[copies[root][0]].dest
    for i,j in uses[root]:
        op=trace.ops[i]
        nxt=trace.ops[i+1]
        if op.srcs[j]==relay and nxt.code=='add' and op.dest in nxt.srcs:
            yield relay,op.dest,nxt.dest


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('source',type=Path)
    parser.add_argument('label')
    parser.add_argument('--seconds',type=float,default=130)
    parser.add_argument('--cap',type=int,default=665)
    parser.add_argument('--radius',type=int,default=8)
    parser.add_argument('--primary',type=int,choices=(29,30),default=30)
    args=parser.parse_args()
    tick=time.monotonic
    start=tick()
    base,_=ea.parse_ir_to_ssa(args.source.read_text())
    _, copies, uses=input_routes(base)
    root=args.primary
    other=59-root
    c1,c2=copies[root]
    old_nodes=(root,base.ops[c1].dest,base.ops[c2].dest)
    first=uses[root][0][0]
    consumer=next(i for i,op in enumerate(base.ops) if base.ops[first].dest in op.srcs)
    peer_writes=[i for group in copies for i in group if abs(i-first)<=18 and i not in (c1,c2)]
    variants=list(product(((),(first,),(first,consumer)),range(first-args.radius,first+args.radius+1),
                          list(combinations(peer_writes+[c2],2))))
    rng=random.Random(529)
    rng.shuffle(variants)
    old_part=tuple(old_nodes.index(base.ops[i].srcs[j]) for i,j in uses[root])
    parts=[old_part]+[p for p in product(range(3),repeat=4) if p!=old_part and 1 in p and p[-1]==2]
    screen=Screen(base,8)
    prices=np.asarray([np.diff(p,axis=0) for p in screen.prefixes])
    seen=set()
    count=Counter()
    best=args.cap
    quality=()
    for head,gap,pair in variants:
        if tick()-start>args.seconds:
            break
        for order in permutations((c1,*pair)):
            for part in parts:
                edits=dict(zip(uses[root],(old_nodes[p] for p in part)))
                outcome=schedule(base,head,gap,order,edits,prices)
                count['trials']+=1
                if outcome is None:
                    count['dependencies']+=1
                    continue
                trace,translated=outcome
                key=tuple(trace.ops),trace.outputs
                if key in seen:
                    continue
                seen.add(key)
                lower=floor(trace,translated)
                if lower>best*SCALE:
                    count['screened']+=1
                    continue
                pins=list(handoff(trace,other))
                if not pins:
                    count['no_handoff']+=1
                    continue
                for pinned in pins:
                    addr,score,exact=allocate(trace,pinned,best)
                    assert score*SCALE>=lower
                    count[str(score) if addr and exact else 'excluded' if exact else 'unresolved']+=1
                    if not addr or not exact:
                        continue
                    routes=analyze(trace,addr,(root,other))
                    rank=(part!=old_part,len(set(part)),len(set(map(ea.addr_cost,routes[root][2]))))
                    if score<best or score==best and rank>quality:
                        best,quality=score,rank
                        ir=ea.emit_ir_from_ssa(trace,addr)
                        assert ea.verify_and_score_ir(ir)==score
                        (HERE/f'{args.label}.ir').write_text(ir)
                        recipe=(str(args.source),head,gap,order,root,part,pinned,score,routes)
                        (HERE/f'{args.label}.recipe').write_text(repr(recipe)+'\n')
                        print('witness',recipe,'floor',lower/SCALE,flush=True)
                    if best<665:
                        break
        if best<665:
            break
    print('summary',len(seen),dict(count),round(tick()-start,1),flush=True)

if __name__=='__main__':
    main()

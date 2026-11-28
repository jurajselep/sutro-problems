import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import random
import sys
import time

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob('attempt_0355*/work'))))
from exchange import allocate, ea, graph, pairs, valid

def lives(ops, outputs):
    birth = {v: 0 for v in range(32)}
    end = {v: 1 for v in range(32)}
    for i, op in enumerate(ops, 1):
        birth[op.dest] = end[op.dest] = i
        for s in op.srcs:
            end[s] = i
    for v in outputs:
        end[v] = len(ops) + 1
    return birth, end

def all_cases(paths):
    for path in paths:
        ir = path.read_text()
        if ea.verify_and_score_ir(ir) > 665:
            continue
        p, loc = ea.parse_ir_to_ssa(ir)
        roots, uses = graph(p)
        b, e = lives(p.ops, p.outputs)
        for x,y in pairs(p):
            if min(loc[x],loc[y]) > 4 or {x,y} & set(p.outputs):
                continue
            cheap = min((x,y), key=loc.__getitem__)
            readers = {v for v,_ in uses[x]+uses[y]} - {x,y}
            if len(readers) < 2:
                continue
            root = roots[x]
            ops = [ea.SSAOp(op.code, op.dest, tuple(root if s in (x,y) else s for s in op.srcs))
                   for op in p.ops if op.dest not in (x,y)]
            marks = {op.dest for op in ops if b[cheap] < b[op.dest] <= e[cheap]}
            if marks:
                yield path, p.outputs, loc, ops, x, y, cheap, root, readers, marks, max(e[x]-b[x],e[y]-b[y])

def variants(case, order, partial):
    path, outs, loc, _, x, y, cheap, root, readers, marks, span = case
    readers = [op.dest for op in order if op.dest in readers]
    b, e = lives(order, outs)
    if any(b[s] >= b[op.dest] for op in order for s in op.srcs):
        return
    for size in range(2 if partial else len(readers), len(readers)+1):
        for picked in combinations(readers, size):
            if partial and size == len(readers):
                continue
            first, last = b[picked[0]], b[picked[-1]]
            for offset in range(min(3, first - b[root], span - (last-first) - 1)):
                gap = first - 1 - offset
                if gap < b[root]:
                    continue
                raw = [ea.SSAOp(op.code,op.dest,tuple(x if s==root else s for s in op.srcs))
                       if op.dest in picked else op for op in order]
                raw.insert(gap,ea.SSAOp('copy',x,(root,)))
                b2,e2 = lives(raw,outs)
                slots = [b2[v] for v in marks]
                tier = ea.addr_cost(loc[cheap])
                candidates = [v for v in b2 if v != x and ea.addr_cost(loc[v]) > tier
                              and any(b2[v] < g <= e2[v] for g in slots)]
                if not candidates:
                    continue
                p = valid(raw,outs)
                ids = {**{v:v for v in range(32)},**{op.dest:i for i,op in enumerate(raw,32)}}
                yield p, tuple(sorted(ids[v] for v in candidates)), tier, raw, candidates, picked, span-(e2[x]-b2[x])

def run(args):
    stop=time.monotonic()+args.seconds
    rng=random.Random(542)
    stats=Counter()
    best=args.cap+1
    seen=set()
    cases=list(all_cases(args.paths))
    print('cases',[(str(c[0]),*c[4:9],c[-1]) for c in cases],flush=True)
    jobs=[(c,c[3]) for c in cases]
    if args.mode=='slide':
        other=[]
        for c in cases:
            ops=c[3]
            anchors=[i for i,op in enumerate(ops) if op.dest in c[8] | c[9]]
            for i in range(len(ops)):
                if min(abs(i-j) for j in anchors)>9:
                    continue
                for width in (1,2,3):
                    if i+width>len(ops):
                        continue
                    remaining=ops[:i]+ops[i+width:]
                    for j in range(max(0,i-10),min(len(remaining),i+10)+1):
                        if j!=i:
                            other.append((c,remaining[:j]+ops[i:i+width]+remaining[j:]))
        rng.shuffle(other)
        jobs+=other
    for case,order in jobs:
        if time.monotonic()>stop:
            break
        for p, eligible, tier, raw, candidates, picked, shrink in variants(case,order,args.partial):
            key=tuple(p.ops),eligible,tier
            if key in seen:
                continue
            seen.add(key)
            loc,score,exact=allocate(p,cutoff=best+1 if best<=args.cap else best,
                                     eligible=eligible,eligible_tier=tier,max_tier=8,time_limit=.8)
            if loc is None:
                stats['cutoff' if score >= (best+1 if best<=args.cap else best) and score<10**9 else 'undecided']+=1
                continue
            stats[(score,exact)]+=1
            if score >= best:
                continue
            best=score
            ir=ea.emit_ir_from_ssa(p,loc)
            assert ea.verify_and_score_ir(ir)==score
            hits=[(v,loc[i]) for i,v in zip(eligible,sorted(candidates,key=lambda v:v if v<32 else next(i for i,o in enumerate(raw,32) if o.dest==v))) if ea.addr_cost(loc[i])==tier]
            detail=dict(seed=str(case[0]),pair=case[4:6],cheap=case[6],root=case[7],
                        picks=picked,shrink=shrink,hits=hits,score=score,exact=exact,
                        schedule=[(o.dest,o.code,o.srcs) for o in raw])
            (WORK/(args.label+'.ir')).write_text(ir)
            (WORK/(args.label+'.recipe')).write_text(repr(detail)+'\n')
            print({k:v for k,v in detail.items() if k!='schedule'},flush=True)
    print('finish',len(seen),dict(stats),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('paths',type=Path,nargs='+')
    ap.add_argument('--mode',choices=['fixed','slide'],default='fixed')
    ap.add_argument('--partial',action='store_true')
    ap.add_argument('--seconds',type=int,default=75)
    ap.add_argument('--cap',type=int,default=710)
    run(ap.parse_args())

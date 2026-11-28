import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import random
import sys
import time

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob('attempt_0355*/work'))))
from exchange import allocate, ea, graph, pairs, valid
from rents import Rents, SCALE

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
                sources = tuple(v for v in b if roots[v] == root and v not in (x, y))
                branches = tuple({v for v,_ in uses[w]} - {x,y} for w in (x,y))
                yield (path, p.outputs, loc, ops, x, y, cheap, root, readers, marks,
                       max(e[x]-b[x],e[y]-b[y]), sources, branches, b, e)

def variants(case, order, mode):
    path, outs, loc, _, x, y, cheap, root, readers, marks, span, sources, branches, old_b, old_e = case
    readers = [op.dest for op in order if op.dest in readers]
    b, _ = lives(order, outs)
    if any(b[s] >= b[op.dest] for op in order for s in op.srcs):
        return
    for size in range(2 if mode != "full" else len(readers), len(readers)+1):
        for picked in combinations(readers, size):
            if any(not arc.intersection(picked) for arc in branches):
                continue
            if mode == "partial" and size == len(readers):
                continue
            first, last = b[picked[0]], b[picked[-1]]
            bypass = tuple(v for v in readers if v not in picked)
            allowed = [tuple(s for s in sources if b[s] < b[v]) for v in bypass]
            for offset in range(min(3, span - (last-first) - 1)):
                gap = first - 1 - offset
                for source in sources:
                    if b[source] > gap:
                        continue
                    for taps in product(*allowed):
                        route = dict(zip(bypass,taps))
                        route.update(dict.fromkeys(picked,x))
                        raw = [ea.SSAOp(op.code,op.dest,tuple(route[op.dest] if s==root else s for s in op.srcs))
                               if op.dest in route else op for op in order]
                        raw.insert(gap,ea.SSAOp('copy',x,(source,)))
                        b2,e2 = lives(raw,outs)
                        if any(e2[o.dest] == b2[o.dest] for o in raw):
                            continue
                        tier = ea.addr_cost(loc[cheap])
                        candidates = [v for v in b2 if v != x and ea.addr_cost(loc[v]) >= tier
                                      and (tier==1 or ea.addr_cost(loc[v])>tier)
                                      and (
                                          any(b2[v] < b2[a] <= e2[v] and
                                              (ea.addr_cost(loc[v]) > tier or not old_b[v] < old_b[a] <= old_e[v])
                                              for a in marks)
                                          or max(b2[v],old_b[cheap]) < min(e2[v],old_e[cheap])
                                      )]
                        if not candidates:
                            continue
                        p = valid(raw,outs)
                        ids = {**{v:v for v in range(32)},**{op.dest:i for i,op in enumerate(raw,32)}}
                        yield p, tuple(sorted(ids[v] for v in candidates)), tier, raw, candidates, picked, span-(e2[x]-b2[x]), route

def run(args):
    stop=time.monotonic()+args.seconds
    rng=random.Random(542)
    stats=Counter()
    best=args.cap+1
    seen=set()
    cases=list(all_cases(args.paths))
    print('cases',[(str(c[0]),*c[4:9],c[10]) for c in cases],flush=True)
    rents={path:Rents(ea.parse_ir_to_ssa(path.read_text())[0]) for path in {c[0] for c in cases}}
    jobs=[(c,c[3]) for c in cases]
    if args.mode in ('slide','coupled'):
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
        if args.mode=='coupled':
            paired=[]
            # First gather a pair of distant consumers closer. Then vary a
            # second endpoint by shifting one adjacent independent operation.
            for case,order in other:
                original={o.dest:i for i,o in enumerate(case[3])}
                positions={o.dest:i for i,o in enumerate(order)}
                pivots=[positions[v] for v in case[8] if positions[v]!=original[v]]
                if not pivots:
                    continue
                distant=[positions[v] for v in case[8] if abs(positions[v]-pivots[0])>=4]
                for at in distant:
                    for j in (at-3,at-2,at+2,at+3):
                        if 0<=j<len(order):
                            perm=list(order)
                            perm.insert(j,perm.pop(at))
                            paired.append((case,perm))
            rng.shuffle(paired)
            other=paired
        jobs+=other
    for case,order in jobs:
        if time.monotonic()>stop:
            break
        for p, eligible, tier, raw, candidates, picked, shrink, route in variants(case,order,args.routing):
            key=tuple(p.ops),eligible,tier
            if key in seen:
                continue
            seen.add(key)
            cap=min(best,args.cap)
            lower=rents[case[0]].lower(p,raw,eligible,tier)
            if lower>cap*SCALE:
                stats['dual cutoff']+=1
                continue
            loc,score,exact=allocate(p,cutoff=cap+1,
                                     eligible=eligible,eligible_tier=tier,max_tier=8,time_limit=.8)
            if loc is None:
                stats['cutoff' if score>cap and score<10**9 else 'undecided']+=1
                continue
            stats[(score,exact)]+=1
            if score >= best:
                continue
            best=score
            ids = {**{v:v for v in range(32)}, **{o.dest:i for i,o in enumerate(raw,32)}}
            winner = next(v for v in candidates if ea.addr_cost(loc[ids[v]])==tier)
            former_addr, current_addr = case[2][case[6]], loc[ids[winner]]
            if former_addr != current_addr:
                loc = {i:(former_addr if addr==current_addr else current_addr if addr==former_addr else addr)
                       for i,addr in loc.items()}
            ir=ea.emit_ir_from_ssa(p,loc)
            assert ea.verify_and_score_ir(ir)==score
            hits=[(winner,former_addr)]
            detail=dict(seed=str(case[0]),pair=case[4:6],cheap=case[6],root=case[7],
                        picks=picked,route=route,shrink=shrink,hits=hits,score=score,exact=exact,
                        schedule=[(o.dest,o.code,o.srcs) for o in raw])
            (WORK/(args.label+'.ir')).write_text(ir)
            (WORK/(args.label+'.recipe')).write_text(repr(detail)+'\n')
            print({k:v for k,v in detail.items() if k!='schedule'},flush=True)
    print('finish',len(seen),dict(stats),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('paths',type=Path,nargs='+')
    ap.add_argument('--mode',choices=['fixed','slide','coupled'],default='fixed')
    ap.add_argument('--routing',choices=['partial','full','both'],default='both')
    ap.add_argument('--seconds',type=int,default=75)
    ap.add_argument('--cap',type=int,default=710)
    run(ap.parse_args())

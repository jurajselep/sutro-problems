"""Enumerate copy coalescences and force the released address-one cut."""
from collections import Counter
from math import isqrt
from pathlib import Path
import argparse
import random
import sys
import time

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path[:0] = [str(next(ATTEMPTS.glob('attempt_0119*/work'))),
                str(next(ATTEMPTS.glob('attempt_0292*/work')))]
from coalesce import ea, graph, pairs, valid
import inspect

def constrained_allocator():
    source = inspect.getsource(ea.solve_tier_exact)
    source = source.replace('time_limit: float = 0.35,',
                            'time_limit: float = 0.35, eligible=(), eligible_tier=1,')
    pivot = '    # Stage 1: Exact continuous LP relaxation'
    extra = """    if eligible:
        cols = [v * nT + eligible_tier - 1 for v in eligible]
        row = coo_matrix(([-1.0] * len(cols), ([0] * len(cols), cols)),
                         shape=(1, nX)).tocsc()
        A_ub = row if A_ub is None else vstack([A_ub, row], format="csc")
        b_ub = np.append(b_ub, -1.0)
        row_idx += 1

"""
    assert source.count(pivot) == 1
    scope = dict(vars(ea))
    exec(source.replace(pivot, extra + pivot), scope)
    return scope['solve_tier_exact']


allocate = constrained_allocator()


def make_case(path, any_cheap=False):
    ir = path.read_text()
    p, loc = ea.parse_ir_to_ssa(ir)
    roots, uses = graph(p)
    print('seed', path, ea.verify_and_score_ir(ir), flush=True)
    for a, b in pairs(p):
        if not any_cheap and loc[a] != 1:
            continue
        readers = {v for v, _ in uses[a] + uses[b]} - {a,b}
        nodes = {op.dest: ea.SSAOp(op.code, op.dest, tuple(a if s == b else s for s in op.srcs))
                 for op in p.ops if op.dest not in (a, b)}
        if not readers <= nodes.keys():
            continue
        cuts = [v for v in nodes if a < v <= max(v for v,_ in uses[a])]
        span = max(max(v for v,_ in uses[a])-a, max(v for v,_ in uses[b])-b)
        yield a,b,roots[a],readers,nodes,cuts,span,p.outputs,loc


def candidate(case, order, capture=False, target_tier=1, require_shrink=True):
    a,b,root,readers,nodes,cuts,span,outs,loc = case
    ops = [nodes[v] for v in order]
    first = next(i for i,v in enumerate(order) if v in readers)
    ops.insert(first,ea.SSAOp('copy',a,(root,)))
    variants = [(ops,None)]
    if capture:
        for cut in cuts:
            gap = next(i for i, op in enumerate(ops) if op.dest == cut)
            for source in sorted({s for op in ops[gap:gap+5] for s in op.srcs} - {root,a,b}):
                if source >= 32 and source not in {op.dest for op in ops[:gap]}:
                    continue
                readers2 = [op.dest for op in ops[gap:gap+8] if source in op.srcs]
                for count in range(1,len(readers2)+1):
                    picked = set(readers2[:count])
                    cap = max(nodes) + 1
                    raw = [ea.SSAOp(op.code,op.dest,tuple(cap if s==source else s for s in op.srcs))
                           if op.dest in picked else op for op in ops]
                    raw.insert(gap,ea.SSAOp('copy',cap,(source,)))
                    variants.append((raw,cap))
    for raw, cap in variants:
        p = valid(raw,outs)
        if p is None:
            continue
        ids = {op.dest:i for i,op in enumerate(raw,32)}
        _,birth,end,*_ = ea.extract_liveness_and_cliques(p)
        shrink = span-(end[ids[a]] - birth[ids[a]])
        if require_shrink and shrink <= 0:
            continue
        aligned = [ids[v]-31 for v in cuts]
        eligible = tuple(i for original,i in ids.items() if original != a
                         and (original not in loc or isqrt(loc[original]-1)+1 > target_tier)
                         and any(birth[i] < g <= end[i] for g in aligned))
        if cap is not None:
            eligible = (ids[cap],) if ids[cap] in eligible else ()
        if eligible:
            yield p,eligible,raw,shrink,aligned


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument('paths',type=Path,nargs='+')
    parser.add_argument('--mode',choices=['fixed','braid','capture'],default='fixed')
    parser.add_argument('--seconds',type=int,default=85)
    parser.add_argument('--cutoff',type=int,default=680)
    parser.add_argument('--shard',type=int,default=0)
    parser.add_argument('--shards',type=int,default=1)
    args=parser.parse_args()
    stop=time.monotonic()+args.seconds
    cases=[(path,case) for path in args.paths for case in make_case(path)]
    stats=Counter()
    seen=set()
    best=args.cutoff
    rank=(best,0)
    work=[(path,case,tuple(case[4])) for path,case in cases]
    if args.mode!='fixed':
        # Exchange two neighboring runs, keeping each run's internal order.
        # The pivot must touch a consumer or released cut, so the search stays local.
        for path,case in cases:
            order=tuple(case[4])
            anchors={order.index(v) for v in case[3] | set(case[5])}
            for pivot in range(1,len(order)):
                if min(abs(pivot-i) for i in anchors)>3:
                    continue
                for L in range(1,min(5,pivot)+1):
                    for R in range(1,min(5,len(order)-pivot)+1):
                        left,right=order[pivot-L:pivot],order[pivot:pivot+R]
                        work.append((path,case,order[:pivot-L]+right+left+order[pivot+R:]))
        random.Random(355).shuffle(work)
    out=WORK/f'{args.mode}_{args.shard}'
    for serial,(path,case,order) in enumerate(work):
        if serial % args.shards != args.shard:
            continue
        if time.monotonic()>stop:
            break
        stats['orders']+=1
        for p,eligible,raw,shrink,cuts in candidate(case,order,args.mode=='capture'):
            if time.monotonic()>stop:
                break
            key=tuple(p.ops),eligible
            if key in seen:
                continue
            seen.add(key)
            loc,score,exact=allocate(p,cutoff=best+1 if best<args.cutoff else best,
                                     eligible=eligible,time_limit=0.8)
            stats['feasible' if loc else 'cutoff or timeout']+=1
            if loc is None:
                continue
            stats[score]+=1
            if score >= best and (score,-shrink)>=rank:
                continue
            best=score
            rank=score,-shrink
            ir=ea.emit_ir_from_ssa(p,loc)
            assert ea.verify_and_score_ir(ir)==score
            hits=[(raw[i-32].dest,raw[i-32].code) for i in eligible if loc[i]==1]
            assert hits
            out.with_suffix('.ir').write_text(ir)
            swaps=[(v,w) for v,w in zip(case[4],order) if v!=w]
            detail=dict(seed=str(path),replicas=case[:3],readers=sorted(case[3]),
                        span=case[6],shrink=shrink,cuts=cuts,hits=hits,exact=exact,
                        score=score,permutation=swaps)
            out.with_suffix('.txt').write_text(repr(detail)+'\n')
            print(detail,flush=True)
    print('finish',dict(stats),flush=True)


if __name__=='__main__':
    run()

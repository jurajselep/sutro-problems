"""Exhaust consumer repartition for nearby copy chains after a slot handover."""
import argparse
from ast import literal_eval
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys
import time

WORK=Path(__file__).resolve().parent
sys.path.insert(0,str(next(WORK.parents[1].glob('attempt_0119*/work'))))
from coalesce import ea, graph, valid
from force_slot import allocator

def routes(p, root, value, forced):
    targets = [op for op in p.ops if op.code=='copy' and root[op.dest]==value]
    copies = [op.dest for op in targets]
    slots = [((op.dest,k),s)
             for op in p.ops for k,s in enumerate(op.srcs) if root[s]==value]
    choices = [tuple(v for v in [value,*copies] if v < d) for (d,k),s in slots]
    for assignments in product(*choices):
        if not forced.issubset(assignments):
            continue
        yield {slot:s_new for (slot,s_old),s_new in zip(slots,assignments) if s_old!=s_new}

def run(p, layout, detail, args):
    alloc=allocator(ea)
    root, uses=graph(p)
    target, _, l, h = detail['new']
    span=max(e-b for _,b,e in detail['old'])
    opponent = {i for old,i,l,h in detail['occupants']}
    cuts=detail['cuts']
    _, birth,end,*_=ea.extract_liveness_and_cliques(p)
    roots = sorted({root[op.dest] for op in p.ops if op.code=='copy' and root[op.dest]!=root[target]
                    and any(birth[op.dest]<cut+args.radius and end[op.dest]>cut-args.radius for cut in cuts)})
    opposed = {root[v] for v in opponent}
    if args.include_merged:
        roots.append(root[target])
    groups = {v:list(routes(p,root,v,{x for x in {*opponent,target} if root[x]==v})) for v in roots}
    print('menu',[(v,len(g),v in opposed) for v,g in groups.items()],flush=True)
    best=665
    begin=time.monotonic()
    stats=Counter()
    seen=set()
    for num in [1,2]:
        for batch in combinations(roots,num):
            if num==2 and not opposed.intersection(batch):
                continue
            for replacements in product(*(groups[v] for v in batch)):
                if time.monotonic()-begin>=args.seconds:
                    print('timeout',dict(stats),flush=True)
                    return
                if any(not x for x in replacements):
                    continue
                sub = {slot:v for repl in replacements for slot,v in repl.items()}
                changed = [ea.SSAOp(op.code,op.dest,tuple(sub.get((op.dest,k),s)
                           for k,s in enumerate(op.srcs))) for op in p.ops]
                keep = set(p.outputs)
                for op in reversed(changed):
                    if op.dest in keep:
                        keep.update(op.srcs)
                if target not in keep or not opponent.intersection(keep):
                    continue
                changed = [op for op in changed if op.dest in keep]
                q = valid(changed,p.outputs)
                if q is None:
                    continue
                mapping = {op.dest:i for i,op in enumerate(changed,32)}
                _,nb,ne,*_ = ea.extract_liveness_and_cliques(q)
                new_target = mapping[target]
                if ne[new_target]-nb[new_target]>=span:
                    stats['long']+=1
                    continue
                adjusted_cuts = [sum(op.dest<=cut+31 for op in changed) for cut in cuts]
                eligible = {mapping[v] for v in opponent if v in mapping
                            and any(nb[mapping[v]]<=cut<ne[mapping[v]] for cut in adjusted_cuts)}
                if not eligible:
                    stats['missed slot']+=1
                    continue
                key=(tuple(q.ops),tuple(sorted(eligible)))
                if key in seen:
                    stats['duplicates']+=1
                    continue
                seen.add(key)
                loc, score, optimal=alloc(q,eligible=eligible,cutoff=best+1,max_tier=8,time_limit=.55)
                if not loc:
                    stats['bound',score]+=1
                    continue
                stats['exact' if optimal else 'feasible',score]+=1
                if score<=best:
                    ir=ea.emit_ir_from_ssa(q,loc)
                    assert ea.verify_and_score_ir(ir)==score
                    details={'batch':batch,'score':score,'changes':sub,'cuts':adjusted_cuts,
                             'merge':(new_target,loc[new_target],nb[new_target],ne[new_target]),
                             'occupant':[(v,nb[v],ne[v]) for v in eligible if loc[v]==1]}
                    stem=f'{args.label}_{score}'
                    path=WORK/f'{stem}.ir'
                    if not path.exists():
                        path.write_text(ir)
                        (WORK/f'{stem}.txt').write_text(repr(details))
                        print('witness',details,flush=True)
                    if score < best:
                        best=score
    print('finish',dict(stats),flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('ir')
    p.add_argument('detail')
    p.add_argument('--radius',type=int,default=13)
    p.add_argument('--seconds',type=float,default=85)
    p.add_argument('--include-merged',action='store_true')
    p.add_argument('--label',default='repartition')
    args=p.parse_args()
    original=Path(args.ir).read_text()
    assert ea.verify_and_score_ir(original) == 665
    prog,layout=ea.parse_ir_to_ssa(original)
    run(prog,layout,literal_eval(Path(args.detail).read_text()),args)

if __name__=='__main__':
    main()

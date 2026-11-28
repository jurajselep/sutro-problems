"""Merge copy consumers and retime the last reads, with full exact coloring."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import random
import sys
import time

WORK = Path(__file__).resolve().parent
sys.path.insert(0,str(next(WORK.parents[1].glob('attempt_0119*/work'))))
from coalesce import ea, pairs, graph, valid

def shift(order, node, anchor, after=False):
    changed = list(order)
    changed.remove(node)
    changed.insert(changed.index(anchor) + after, node)
    return tuple(changed)

def add_copy(ops, root, addresses, competitor, cut):
    if competitor not in addresses:
        return
    dest = max(op.dest for op in ops) + 1
    users = [(idx, op) for idx, op in enumerate(ops) if competitor in op.srcs and idx >= cut]
    for count in range(1, min(3, len(users)) + 1):
        picked = {op.dest for idx, op in users[:count]}
        changed = [ea.SSAOp(op.code, op.dest, tuple(dest if s == competitor else s for s in op.srcs))
                   if op.dest in picked else op for op in ops]
        changed.insert(cut, ea.SSAOp('copy', dest, (competitor,)))
        yield changed, dest

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seeds', nargs='+')
    ap.add_argument('--seconds', type=int, default=90)
    ap.add_argument('--iter', type=int, default=4000)
    ap.add_argument('--label', default='compress')
    ap.add_argument('--insert', action='store_true')
    ap.add_argument('--seed', type=int, default=292)
    ap.add_argument('--roots', type=int, nargs='+')
    args = ap.parse_args()
    begin = time.monotonic()
    rng = random.Random(args.seed)
    stats = Counter()
    best_any, best_exchange = 1000, (1000, 0, 0)
    cases = []
    for filename in args.seeds:
        path = Path(filename)
        ira = path.read_text()
        base, addrs = ea.parse_ir_to_ssa(ira)
        assert ea.verify_and_score_ir(ira) == 665
        _, births, ends, reads, *_ = ea.extract_liveness_and_cliques(base)
        root, uses = graph(base)
        nodes = {op.dest: op for op in base.ops}
        for a,b in pairs(base):
            if addrs[a] != 1 or (args.roots and root[a] not in args.roots):
                continue
            consumers = sorted({v for v,i in uses[a] + uses[b]} - {a,b})
            if any(v not in nodes for v in consumers):
                continue
            order = tuple(v for v in nodes if v not in (a,b))
            # Align by surviving instructions from the original tier-one lifetime.
            window = set(range(births[a]+31, ends[a]+31)) - {a,b}
            if not window:
                window = {consumers[0]}
            oldspan = max(ends[a]-births[a], ends[b]-births[b])
            cases.append((path.name, base, addrs, nodes, root, order, a,b,consumers,window,oldspan))
    seen=set()
    for trial in range(args.iter):
        if time.monotonic()-begin >= args.seconds:
            break
        if not cases:
            break
        name,base,addrs,nodes,root,order,a,b,consumers,window,oldspan = cases[trial % len(cases)]
        left, right = consumers[0], consumers[-1]
        if trial >= len(cases):
            if rng.random() < .68:
                anchor = rng.choice([v for v in order if right-17 <= v <= right+5 and v != right])
                order = shift(order,right,anchor,rng.choice((False,True)))
            if rng.random() < .85:
                anchor = rng.choice([v for v in order if left-7 <= v <= left+16 and v != left])
                order = shift(order,left,anchor,rng.choice((False,True)))
            if rng.random() < .65:
                edge = rng.choice((left,right))
                section = [v for v in order if abs(v-edge) < 11]
                v,w = rng.sample(section,2)
                order = shift(order,v,w,rng.choice((False,True)))
        pos = {v:j for j,v in enumerate(order)}
        first = min(pos[v] for v in consumers)
        ops = [ea.SSAOp(nodes[v].code,v,tuple(a if s==b else s for s in nodes[v].srcs)) for v in order]
        ops.insert(first,ea.SSAOp('copy',a,(root[a],)))
        proposals = [(ops,None)]
        if args.insert and trial >= len(cases):
            cut = min(pos[v] for v in window)
            cut += int(cut >= first)
            choice = sorted({s for op in ops[cut:cut+12] for s in op.srcs
                             if s not in {a,b} and root[s] != root[a] and pos.get(s,-1)<cut})
            rng.shuffle(choice)
            for v in choice[:2]:
                proposals.extend(add_copy(ops, root, addrs, v, cut))
        for raw, new_copy in proposals:
            if any(s >= 32 and s not in nodes and s != new_copy for op in raw for s in op.srcs):
                continue
            p = valid(raw,base.outputs)
            if p is None:
                stats['dependency skips'] += 1
                continue
            assert len(p.ops) == len(raw)
            offset = {op.dest: i for i,op in enumerate(raw,32)}
            cuts = [offset[v]-31 for v in window]
            _,birth,end,*_ = ea.extract_liveness_and_cliques(p)
            merged = offset[a]
            shrink = oldspan-(end[merged]-birth[merged])
            key = (name,a,b,tuple(p.ops))
            if key in seen:
                continue
            seen.add(key)
            stats['shorter' if shrink > 0 else 'not shorter'] += 1
            if shrink <= 0 and best_any <= 667:
                continue
            loc,score,exact = ea.solve_tier_exact(p, cutoff=min(672,best_exchange[0]+1),
                                                  max_tier=8, time_limit=0.4)
            stats['allocated' if loc else 'cutoff'] += 1
            if loc is None:
                continue
            stats['exact' if exact else 'feasible'] += 1
            if score < best_any:
                best_any=score
                ir=ea.emit_ir_from_ssa(p,loc)
                assert ea.verify_and_score_ir(ir)==score
                (WORK/f'{args.label}_first.ir').write_text(ir)
                print('first/minimum',score,name,root[a],shrink,flush=True)
            hits = [(op.dest, offset[op.dest],root.get(op.dest), op.code) for op in raw
                    if op.dest != a and loc[offset[op.dest]] == 1
                    and any(birth[offset[op.dest]] <= cut < end[offset[op.dest]] for cut in cuts)
                    and root.get(op.dest) != root[a] and addrs.get(op.dest) != 1]
            if shrink > 0 and hits:
                stats['exchange',score] += 1
                # Favor an early/late B merge and an explicit new capture on score ties.
                rank=(score,-int(new_copy in [v for v,*_ in hits]),-shrink)
                if rank < best_exchange:
                    best_exchange=rank
                    ir=ea.emit_ir_from_ssa(p,loc)
                    assert ea.verify_and_score_ir(ir)==score
                    (WORK/f'{args.label}_exchange.ir').write_text(ir)
                    (WORK/f'{args.label}_detail.txt').write_text(repr({
                        'seed':name, 'score':score, 'pair':(a,b,addrs[a],addrs[b],root[a]),
                        'merge':(merged,birth[merged],end[merged],oldspan,shrink,loc[merged]),
                        'cuts':cuts,'window':sorted(window),'hits':[
                            (v,new,rootv,code,birth[new],end[new]) for v,new,rootv,code in hits],
                        'order':list(order),'inserted':new_copy,
                        'new_sources':[(op.dest,op.srcs) for op in raw if op.dest==new_copy]}))
                    print('exchange',rank,name,root[a],hits,'cuts',cuts,flush=True)
        if trial % 400 == 399:
            print('progress',trial,round(time.monotonic()-begin,1),dict(stats),flush=True)
    print('finish',trial,round(time.monotonic()-begin,1),dict(stats),flush=True)

if __name__=='__main__':
    main()

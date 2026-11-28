"""Exact fixed-trace allocation with paired operand captures."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import argparse
import random
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(next(HERE.parents[1].glob('attempt_0106*/work'))))
from relay import ea, input_routes

def rebuild(base, routes, move=None, reverse=False):
    _, copies, uses = input_routes(base)
    removed = {pos for root in routes for pos in copies[root]}
    new_ops = defaultdict(list)
    replacements = {}
    for idx, (root, (gaps, partition)) in enumerate(routes.items()):
        values = (root, 32 + len(base.ops) + 2*idx, 33 + len(base.ops) + 2*idx)
        for k, gap in enumerate(gaps):
            new_ops[gap].append(ea.SSAOp('copy', values[k+1], (values[k],)))
        replacements.update((use, values[k]) for use, k in zip(uses[root], partition))
    positions = list(range(len(base.ops)))
    if move:
        src, dst = move
        positions.remove(src)
        positions.insert(positions.index(dst), src)
    ops = []
    available = set(range(32))
    for pos in positions:
        copies_at = new_ops[pos]
        if reverse and len(copies_at) > 1:
            copies_at = sorted(copies_at, key=lambda op: int(op.srcs[0] >= 32))
            if len({op.srcs[0] for op in copies_at if op.srcs[0]<32}) >= 2:
                copies_at[:2] = copies_at[:2][::-1]
        op = base.ops[pos]
        block = list(copies_at)
        if pos not in removed:
            src = tuple(replacements.get((pos,k), v) for k,v in enumerate(op.srcs))
            block.append(ea.SSAOp(op.code, op.dest, src))
        for op in block:
            if any(v not in available for v in op.srcs):
                return None
            available.add(op.dest)
            ops.append(op)
    return ea.canonicalize_ssa(ea.SSAProgram(ops, base.outputs))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--limit', type=int, default=150)
    ap.add_argument('--label', default='probe')
    ap.add_argument('--mode', choices=('probe','joint'), default='probe')
    ap.add_argument('--seed', type=int, default=213)
    args = ap.parse_args()
    base,_ = ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    _, copies, uses = input_routes(base)
    rng = random.Random(args.seed)
    counts = Counter()
    best = 680
    quality = ()
    seen = set()
    # Keep a one-copy route as a control for the neighboring operand.
    existing = {r: (tuple(copies[r]), (1,2,2,2) if r==7 else (1,)*4)
                for r in (7,11,15,28,29,30,31)}

    def trial(root, route, other=None, move=None, reverse=False):
        nonlocal best, quality
        routes = {root: route}
        if other:
            routes.update([other])
        p = rebuild(base,routes,move,reverse)
        if p is None:
            counts['dependency'] += 1
            return
        key = tuple(p.ops)
        if key in seen:
            return
        seen.add(key)
        addr,score,exact = ea.solve_tier_exact(p,cutoff=best+1,max_tier=8,time_limit=.65)
        if not addr:
            counts['no_incumbent' if score>=10**9 else 'cutoff'] += 1
            return
        counts[score,exact] += 1
        _,cc,_ = input_routes(p)
        addresses = [addr[root]]+[addr[p.ops[i].dest] for i in cc[root]]
        tiers = list(map(ea.addr_cost,addresses))
        rank = (len(set(tiers)),len(set(route[1])),int(route[0][1]>route[0][0]),int(other is not None),int(move is not None))
        if score < best or score == best and rank>quality:
            ir = ea.emit_ir_from_ssa(p,addr)
            assert ea.verify_and_score_ir(ir)==score
            (HERE/(args.label+'.ir')).write_text(ir)
            print('witness',score,exact,root,route,other,move,reverse,addresses,flush=True)
            best,quality = score,rank

    if args.mode == 'probe':
        trial(29,((109,109),(1,2,2,2)))
        # B[3,3] passes through A[1,3]'s capture boundary; B[3,1] provides
        # a tie benchmark against a separate late capture window.
        menu = list(product((7,29,30,31), ((0,1,2,2),(1,0,2,2),(1,2,2,2),(1,1,2,2),(1,2,1,2)),
                            (None,(82,85),(82,87),(82,88)), (0,1,2,4)))
        rng.shuffle(menu)
        for r,part,move,offset in menu[:args.limit]:
            read = [i for i,_ in uses[r]]
            g1 = min(i for i,k in zip(read,part) if k)
            g2 = min(i for i,k in zip(read,part) if k==2)
            route = ((max(0,g1-offset),g2),part)
            trial(r,route,move=move)
    else:
        eligible = sorted(existing)
        for n in range(args.limit):
            r = rng.choice(eligible)
            s = rng.choice([x for x in eligible if x != r])
            def proposal(root, two):
                read = [i for i,_ in uses[root]]
                part = rng.choice(((0,1,2,2),(1,2,2,2),(1,1,2,2),(1,2,1,2),(1,2,2,1),(1,2,0,2))) if two else rng.choice(((1,)*4,(0,1,1,1),(1,0,1,1),(1,1,0,1)))
                g1 = min(i for i,k in zip(read,part) if k)
                g2 = min((i for i,k in zip(read,part) if k==2),default=g1)
                first = rng.choice([x for x in [copies[root][0], *(g1-d for d in range(7))] if x<=g1])
                second = rng.choice([x for x in [first,*(g2-d for d in range(9))] if x>=first])
                return ((first,second) if two else (first,),part)
            route = proposal(r,True)
            other = (s, existing[s] if n%5==0 else proposal(s,n%5==1))
            pivot = rng.choice([i for i,_ in uses[r]+uses[s]])
            move = (pivot,min(pivot+rng.choice((-4,-2,-1,1,2,4)),len(base.ops)-1)) if n%3==0 else None
            trial(r,route,other,move,reverse=n%2==0)
    print('summary',len(seen),best,dict(counts),flush=True)

if __name__=='__main__':
    main()

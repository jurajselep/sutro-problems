"""Replay separated relay handoffs while rescheduling nearby reductions."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import argparse
import random
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parents[1].glob('attempt_0213*/work'))))
from probe import ea, input_routes

BASE, _ = ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
_, COPIES, USES = input_routes(BASE)


def rebuild(routes, moves):
    removed = {i for r in routes for i in COPIES[r]}
    events = defaultdict(list)
    replacements = {}
    for r, (gaps, part) in routes.items():
        nodes = [r, 1000+2*r, 1001+2*r]
        for k, gap in enumerate(gaps):
            events[gap].append(ea.SSAOp('copy', nodes[k+1], (nodes[k],)))
        for use, k in zip(USES[r], part):
            replacements[use] = nodes[k]
    moved = {src for src, _, _ in moves}
    before, after = defaultdict(list), defaultdict(list)
    for src, gap, side in moves:
        (before if side == 0 else after)[gap].append(src)

    def arithmetic(i):
        op = BASE.ops[i]
        return ea.SSAOp(op.code, op.dest, tuple(replacements.get((i,j), v) for j,v in enumerate(op.srcs)))

    ops = []
    available = set(range(32))
    for i in range(len(BASE.ops)):
        block = [arithmetic(j) for j in before[i]] + events[i]
        block += [arithmetic(j) for j in after[i]]
        if i not in moved and i not in removed:
            block.append(arithmetic(i))
        for op in block:
            if not set(op.srcs) <= available:
                return None
            available.add(op.dest)
            ops.append(op)
    return ea.canonicalize_ssa(ea.SSAProgram(ops, BASE.outputs))


def describe(p, addr, root):
    _, copies, uses = input_routes(p)
    nodes = [root]+[p.ops[i].dest for i in copies[root]]
    return ([addr[v] for v in nodes], [ea.addr_cost(addr[v]) for v in nodes],
            [nodes.index(p.ops[i].srcs[j]) for i,j in uses[root]], copies[root])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['probe','single','paired','braid'])
    ap.add_argument('--limit', type=int, default=1200)
    args = ap.parse_args()
    rng = random.Random(340)
    known = {30:((98,106),(1,1,2,2)),31:((82,),(1,)*4),29:((112,),(1,)*4)}
    reductions = [i for i in range(89,118) if BASE.ops[i].code=='add']
    options = [()]
    options += [((i,g,s),) for i,g,s in product(reductions,range(103,110),range(2))]
    if args.mode == 'probe':
        cases = [(known, m) for m in options if not m or m[0][1]==106]
    elif args.mode == 'single':
        cases = [(known | {30:((a,b),part)}, m)
                 for a,b,part,m in product(range(96,103),range(103,110),
                     ((1,1,2,2),(0,1,2,2),(1,0,2,2)),options)
                 if not m or m[0][1]==b]
    elif args.mode == 'paired':
        cases = []
        for _ in range(10*args.limit):
            a,b = rng.choice((97,98,99,100)),rng.choice((103,104,105,106,107,108,109))
            r = rng.choice((29,31))
            g = known[r][0][0] + rng.randint(-4,4)
            i,j = rng.sample(reductions,2)
            moves = ((i,b,0),(j,b,1))
            cases.append((known | {30:((a,b),rng.choice(((1,1,2,2),(1,0,2,2),(0,1,2,2)))),
                                   r:((g,), (1,)*4)},moves))
    else:
        cases = []
        for _ in range(10*args.limit):
            root = rng.choice((7,29,30,31))
            reads = [i for i,_ in USES[root]]
            part = rng.choice(((1,2,0,2),(1,2,1,2),(0,1,2,2),(1,0,2,2),(1,2,2,1)))
            a=max(0,min(i for i,k in zip(reads,part) if k)-rng.randrange(6))
            b=max(a+1,min(i for i,k in zip(reads,part) if k==2)-rng.randrange(5))
            neighbor = rng.choice([x for x in (7,29,30,31) if x!=root])
            ng = [i for i,_ in USES[neighbor]]
            old = rng.choice(((1,)*4,(0,1,1,1),(1,0,1,1)))
            g = min(i for i,k in zip(ng,old) if k)-rng.randrange(5)
            add = [i for i in range(max(0,b-6),min(len(BASE.ops),b+7)) if BASE.ops[i].code=='add']
            moves = ((rng.choice(add),b,rng.randrange(2)),) if add else ()
            cases.append(({root:((a,b),part),neighbor:((g,),old)},moves))
    if args.mode != 'probe':
        rng.shuffle(cases)
    best = 1000
    quality = ()
    counts = Counter()
    seen = set()
    root = 30
    for routes, moves in cases:
        p = rebuild(routes,moves)
        if p is None or tuple(p.ops) in seen:
            continue
        seen.add(tuple(p.ops))
        root = next(r for r,(g,_) in routes.items() if len(g)==2)
        cutoff = None if args.mode=='probe' else min(best+1,667)
        addr, cost, exact = ea.solve_tier_exact(p,max_tier=8,cutoff=cutoff,time_limit=1.5)
        counts[(cost,exact,bool(addr))] += 1
        if addr and exact:
            info = describe(p,addr,root)
            rank = (len(set(info[1])),len(set(info[2])),info[1][0]>info[1][1]>info[1][2])
            if cost < best or (cost == best and rank > quality):
                best,quality=cost,rank
                ir=ea.emit_ir_from_ssa(p,addr)
                assert ea.verify_and_score_ir(ir)==cost
                (HERE/f'{args.mode}.ir').write_text(ir)
                print('witness',cost,routes,moves,info,flush=True)
        if len(seen) >= args.limit or best <= 664:
            break
    print('summary',len(seen),sorted(counts.items()),flush=True)


if __name__=='__main__':
    main()

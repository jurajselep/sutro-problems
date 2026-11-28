"""Exact allocation with forked input routes on changed two-output schedules."""
from collections import defaultdict
from itertools import combinations
import random
from pathlib import Path
import sys

from dual import ea
from late_pairs import rank
from dual import solve


def make(pg, inputs, choices):
    ops = list(pg.ops)
    routes = {}
    copies = defaultdict(list)
    remove = set()
    for original, (old, staged, offset) in zip(inputs, choices):
        if old is None:
            new = len(pg.ops) + len([x for x in routes.values() if x[0]>=len(pg.ops)+32]) + 32
        else:
            new = old
            remove.add(old)
        routes[original] = (new, frozenset(staged))
        if staged:
            at = min(staged)-32
            at = min(at, max(0,at+offset))
            copies[at].append(ea.SSAOp('copy',new,(original,)))
    source = {}
    for original,(old,_,_) in zip(inputs,choices):
        source[original] = original
        if old is not None:
            source[old] = original
    out=[]
    for i,o in enumerate(ops):
        out.extend(copies[i])
        if o.dest not in remove:
            def redirect(v):
                if v not in source:
                    return v
                root=source[v]
                new, uses=routes[root]
                return new if o.dest in uses else root
            out.append(ea.SSAOp(o.code,o.dest,tuple(redirect(v) for v in o.srcs)))
    return ea.canonicalize_ssa(ea.SSAProgram(out,pg.outputs))


def options(pg, original, aliases, used):
    old = aliases[0] if aliases else None
    for size in range(len(used)+1):
        for subset in combinations(used,size):
            if not subset:
                if old is not None:
                    yield old,subset,0
                continue
            if old is None and size<=1:
                continue
            yield old,subset,0
            yield old,subset,-2


def go(path, keep, subset_limit):
    pg,_=ea.parse_ir_to_ssa(path.read_text())
    tags=ea.decompile_semantics(pg)
    _,price,_=solve(pg,list(range(len(pg.ops))))
    alias=defaultdict(list)
    for o in pg.ops:
        if o.code=='copy':
            alias[tags[o.dest]].append(o.dest)
    stats=defaultdict(list)
    for o in pg.ops:
        if o.code=='mul':
            for v in o.srcs:
                stats[tags[v]].append(o.dest)
    candidates=[]
    for v in range(32):
        aa=alias[tags[v]]
        if len(aa)>1 or any(o.code=='copy' and aa and aa[0] in o.srcs for o in pg.ops):
            continue
        us=stats[tags[v]]
        if len(us)<3:
            continue
        if aa or sum(x>=110 for x in us)>=3:
            candidates.append((v,list(options(pg,v,aa,us)),us))
    rng=random.Random(61)
    global_seen=set()
    pool=[]
    for a,b in combinations(candidates,2):
        x,ox,ux=a
        y,oy,uy=b
        # Keep the split search local to two inputs used in nearby late products.
        if not any(abs(u-v)<=6 and min(u,v)>=99 for u in ux for v in uy):
            continue
        assignments=[(l,r) for l in ox for r in oy]
        rng.shuffle(assignments)
        ranked=[]
        for opts in assignments[:subset_limit]:
            p=make(pg,(x,y),opts)
            key=tuple(o.srcs for o in p.ops)
            if key in global_seen:
                continue
            global_seen.add(key)
            ranked.append((rank(p,[price]),rng.random(),p,opts))
        pool.extend((k,t,p,(x,y),opts) for k,t,p,opts in sorted(ranked,key=lambda r:r[:2])[:keep])
    checked=0
    best=1000
    for _,_,p,inputs,opts in sorted(pool,key=lambda r:r[:2]):
        solution,score,exact=ea.solve_tier_exact(p,max_tier=8,time_limit=1.0)
        best=min(best,score)
        checked+=1
        if solution is None or score>=666:
            continue
        ir=ea.emit_ir_from_ssa(p,solution)
        assert ea.verify_and_score_ir(ir)==score
        Path('work/fork_witness.ir').write_text(ir)
        print('witness',score,inputs,opts,exact,flush=True)
        break
    print(path,'screened',len(global_seen),'exact',checked,'best',best,flush=True)
    return best


for arg in sys.argv[1:]:
    if go(Path(arg),5,170)<666:
        break

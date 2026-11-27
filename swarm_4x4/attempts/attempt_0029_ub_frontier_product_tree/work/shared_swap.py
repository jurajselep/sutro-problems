"""Swap products across a common nonfinal add and rewrite both reductions."""
from collections import Counter
from itertools import combinations, product
from multiprocessing import Pool
import json
import sys

from frontier import Seed, W, NAMES, ea, save


def rewrite(seed, owner, pos, timing):
    muls, adds, old = seed.parts[owner]
    vals = muls+adds
    for tree_id, tree in enumerate(ea.ALL_15_TREES):
        at = pos.copy()
        sig = muls[:]
        ops = []
        for step,(a,b) in enumerate(tree):
            v = adds[step]
            sig.append(frozenset((sig[a],sig[b])))
            ar = max(at[vals[a]],at[vals[b]])+1
            if timing == 'anchored' or step == 2:
                ar = max(ar,seed.pos[v])
            at[v] = ar
            ops.append((ar,ea.SSAOp('add',v,(vals[a],vals[b]))))
        if sig[-1] == old:
            continue
        cost = sum(max(at[vals[a]],at[vals[b]])-min(at[vals[a]],at[vals[b]])
                   for a,b in tree) + 2*max(0,at[adds[-1]]-seed.pos[adds[-1]])
        yield cost,tree_id,ops


def jobs(seed, radius):
    products = sorted((m,idx) for idx,(muls,_,_) in seed.parts.items() for m in muls)
    for (m,i),(n,j) in combinations(products,2):
        if i==j or n-m>radius:
            continue
        if not set(seed.roots[v] for v in seed.ops[m].srcs).intersection(
            seed.roots[v] for v in seed.ops[n].srcs
        ):
            continue
        cuts = [c for c,owner in seed.cuts.items() if m<c<n and owner in (i,j)]
        if cuts:
            yield m,i,n,j,cuts[0]


def variants(seed, m,i,n,j, cut, width):
    pos = seed.pos.copy()
    pos[m],pos[n] = pos[n],pos[m]
    skip = set(seed.parts[i][1]+seed.parts[j][1]+[m,n])
    base = [(pos[o.dest],o) for o in seed.pg.ops if o.dest not in skip]
    for q in (m,n):
        op = seed.ops[q]
        sources = []
        for s in op.srcs:
            allowed = [v for v in seed.copies[seed.roots[s]] if pos.get(v,0)<pos[q]]
            sources.append(s if s in allowed else allowed[-1])
        base.append((pos[q],ea.SSAOp('mul',q,tuple(sources))))
    for mode in ('anchored','eager'):
        options = [sorted(rewrite(seed,idx,pos,mode),key=lambda x:x[:2])[:width]
                   for idx in (i,j)]
        for (_,a,adds_a),(_,b,adds_b) in product(*options):
            owner=seed.cuts[cut]
            mover,early_late = (m,1) if owner==i else (n,-1)
            partials=seed.parts[owner][1][:-1]
            old=sum(seed.pos[v]<seed.pos[mover] for v in partials)
            new=sum(t<pos[mover] for t,o in adds_a+adds_b if o.dest in partials)
            if (new-old)*early_late<=0:
                continue
            ops = [op for _,op in sorted(base+adds_a+adds_b,key=lambda x:x[0])]
            yield mode,a,b,ea.canonicalize_ssa(ea.SSAProgram(ops,seed.pg.outputs))


def worker(task):
    name, group, width, out = task
    seed = Seed((W/(name+'.ir')).read_text())
    counts = Counter()
    results = []
    seen = set()
    for m,i,n,j,cut in group:
        for mode,a,b,pg in variants(seed,m,i,n,j,cut,width):
            key = (tuple((o.code,o.srcs) for o in pg.ops), tuple(pg.outputs))
            if key in seen:
                counts['duplicate'] += 1
                continue
            seen.add(key)
            assn,score,opt=ea.solve_tier_exact(pg,cutoff=685,time_limit=.2)
            counts['optimal' if opt else 'filtered' if score<10**9 else 'unresolved'] += 1
            if score<10**9:
                counts[f'cost_{score}'] += 1
            if assn is not None:
                counts['feasible'] += 1
                if score<=674:
                    path = save(pg,score,(name,m,i,n,j,cut,mode,a,b),out,assn)
                    results.append((score,path,opt))
    return dict(seed=name,jobs=len(group),counts=counts,verified=results)


if __name__ == '__main__':
    radius,width,workers=map(int,sys.argv[1:4])
    out = W/'shared_swap'
    out.mkdir(exist_ok=True)
    tasks=[]
    for name in NAMES:
        seed = Seed((W/(name+'.ir')).read_text())
        pairs = list(jobs(seed,radius))
        tasks.extend((name,pairs[k:k+3],width,out) for k in range(0,len(pairs),3))
    import random
    random.Random(49).shuffle(tasks)
    with Pool(workers) as pool:
        for row in pool.imap_unordered(worker,tasks):
            print(json.dumps(row),flush=True)

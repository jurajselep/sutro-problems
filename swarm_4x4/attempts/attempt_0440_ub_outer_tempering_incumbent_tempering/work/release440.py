"""Enumerate coupled independent insertion gaps for decoder, exterior
product, and staging-copy operations, with exact tier coloring."""
import argparse
from itertools import combinations
from seam440 import *

def parameters(p, rng, idx):
    parts=list(alternatives(p,idx))
    if parts:
        opts, ext, copy = rng.choice(parts)
        branch = rng.choice(opts if rng.random()<.65 else opts[:1])
        outer = {o.dest:o for o in branch}
        v = set(outer)
        ext_leaves = {x for o in opts[0] for x in o.srcs} & ext
        v |= ext_leaves
        definitions = {o.dest:o for o in p.ops}
        groups = {x for w in ext_leaves for x in definitions[w].srcs if x in copy}
        if groups:
            v |= {rng.choice(sorted(groups))}
        group_members = {o.dest for o in p.ops if set(o.srcs)&groups and o.dest not in v}
        if group_members and rng.random()<.5:
            v |= {rng.choice(sorted(group_members))}
        if rng.random()<.26:
            tile,_,_=classify_parts(p,idx)
            v.add(rng.choice(sorted(tile)))
        return v, outer
    return set(), {}

def insert(p, rng, idx):
    v, rewrite = parameters(p,rng,idx)
    if not v:
        return
    return place(p, v, rewrite, rng)

def place(p, v, rewrite, rng):
    mov = [rewrite.get(o.dest,o) for o in p.ops if o.dest in v]
    fixed = [o for o in p.ops if o.dest not in v]
    named = {o.dest:o for o in p.ops} | rewrite
    users = defaultdict(set)
    for o in named.values():
        for s in o.srcs:
            users[s].add(o.dest)
    # Place producers and consumers independently, accounting for dependencies
    # on movable peers through the minimum and maximum reachable fixed gaps.
    placed={o.dest for o in fixed}
    while mov:
        slot={o.dest:i for i,o in enumerate(fixed)}
        ready=[o for o in mov if set(o.srcs).isdisjoint(v-placed)]
        assert ready
        o=rng.choice(ready)
        lower = max((slot.get(s,-1)+1 for s in o.srcs),default=0)
        later = set(users[o.dest])
        follow=list(later & (v-placed))
        while follow:
            for u in users[follow.pop()]-later:
                later.add(u)
                if u in v-placed:
                    follow.append(u)
        upper = min((slot[u] for u in later if u in slot),default=len(fixed))
        assert lower<=upper
        prior = sum(y.dest<o.dest for y in fixed)
        mid = min(upper,max(lower,prior+rng.choice((-5,-2,-1,0,0,1,2,5))))
        gap = rng.choice((lower,upper,(lower+upper)//2,mid,mid,mid,max(lower,upper-1)))
        fixed.insert(gap,o)
        mov.remove(o)
        placed.add(o.dest)
    return canonicalize_ssa(SSAProgram(fixed,p.outputs))

def main(args):
    ir=Path(args.input).read_text()
    best = verify_and_score_ir(ir)
    p,_=parse_ir_to_ssa(ir)
    elite=[(best,p)]
    seen=set()
    attempts=0
    uniq=Counter()
    rng=random.Random(args.seed)
    start=time.monotonic()
    while time.monotonic()-start<args.seconds:
        score,parent=rng.choice(elite[:min(len(elite),5)]) if rng.random()<.8 else rng.choice(elite)
        q=insert(parent,rng,args.tile)
        attempts+=1
        if q is None:
            print('no seam',flush=True)
            break
        key=tuple(q.ops)
        if key in seen:
            continue
        seen.add(key)
        slack = rng.choice((0,1,1,2,2,3,4))
        result,cost,exact=measure(q,cutoff=min(best+4,score+slack),limit=.23)
        if result:
            uniq[cost]+=1
            if cost<best:
                best=cost
                Path(args.output).write_text(result)
                print('best',best,'unique',len(seen),'exact',exact,flush=True)
            if len(elite)<30 or cost<=elite[-1][0]:
                elite.append((cost,q))
                elite.sort(key=lambda x:x[0])
                if len(elite)>30:
                    eliminate=rng.randrange(10,len(elite))
                    del elite[eliminate]
    print('done',best,'unique',len(seen),'attempts',attempts,'accepted',dict(uniq),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('input')
    p.add_argument('output')
    p.add_argument('--seed',type=int,default=440)
    p.add_argument("--tile",type=int,default=1)
    p.add_argument('--seconds',type=float,default=85)
    main(p.parse_args())

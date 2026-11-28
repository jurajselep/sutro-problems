"""Exchange final-k products and change the local reduction or staging topology."""
from collections import defaultdict
from itertools import combinations, permutations
import argparse
import heapq
from pathlib import Path
import random

import numpy as np
from dual import ea, SCALE, solve


def recipes(k):
    if k == 2:
        return [((0,1),)]
    if k == 3:
        return [((a,b),(3,c)) for a,b,c in permutations(range(3)) if a<b]
    results = []
    for a,b in combinations(range(4),2):
        c,d = (j for j in range(4) if j not in (a,b))
        results.extend([((a,b),(4,c),(5,d)),((a,b),(4,d),(5,c))])
        if a==0:
            results.append(((a,b),(c,d),(4,5)))
    return results


def collect(pg, cut):
    sem = ea.decompile_semantics(pg)
    adds = defaultdict(list)
    products = defaultdict(dict)
    live = {}
    for i,o in enumerate(pg.ops):
        if sem[o.dest][0] != 'C':
            continue
        _,cell,mask=sem[o.dest]
        if i < cut:
            live[o.dest]=(cell,mask)
            for src in o.srcs:
                live.pop(src,None)
        elif o.code=='mul':
            products[cell][mask]=o.dest
        else:
            adds[cell].append(o.dest)
    forest=defaultdict(list)
    for v,(c,_) in live.items():
        forest[c].append(v)
    assert all(len(forest[c])+len(products[c])==len(adds[c])+1 for c in products)
    return products,adds,forest


def generate(pg, first, second, products, adds, forest, recipe1, recipe2, slide, stage, exchange):
    ops=list(pg.ops)
    x,y=exchange
    priority={o.dest: 16*(o.dest-32) for o in ops}
    if slide==0:
        priority[x],priority[y]=priority[y],priority[x]
    elif slide==1:
        priority[y]=priority[x]-2
        priority[x]+=4
    else:
        priority[x]=priority[y]+2
        priority[y]-=4
    for c,recipe in zip((first,second),(recipe1,recipe2)):
        if recipe is None:
            for v in adds[c]:
                priority[v] += priority[x if c==first else y] - 16*((x if c==first else y)-32)
            continue
        vals=forest[c]+list(products[c].values())+adds[c]
        for dest,(i,j) in zip(adds[c],recipe):
            lhs,rhs=vals[i],vals[j]
            ops[dest-32]=ea.SSAOp('add',dest,(lhs,rhs))
            priority[dest]=max(priority[lhs],priority[rhs])+1
    copies={o.dest:o.srcs[0] for o in ops if o.code=='copy'}
    for v in (x,y):
        for src in ops[v-32].srcs:
            if src in copies and priority[src]>priority[v]:
                priority[src]=priority[v]-1
    if stage==1:
        # Bypass a staged operand for the product brought forward.
        early=min((x,y),key=priority.get)
        ins=ops[early-32]
        src=tuple(copies.get(v,v) for v in ins.srcs)
        if src == ins.srcs:
            return
        ops[early-32]=ea.SSAOp('mul',early,src)
    if stage>=2:
        # Stage A[0,3] for a contiguous subset of final-k products.
        operand = 2 if stage >= 5 else 3
        pick = 2+(stage-2)%3
        uses=sorted((o.dest for o in ops if operand in o.srcs), key=priority.get)
        if pick==2:
            idxs=uses
        elif pick==3:
            idxs=uses[:2]
        else:
            idxs=uses[2:]
        at=len(ops)+32
        priority[at]=priority[idxs[0]]-1
        ops.append(ea.SSAOp('copy',at,(operand,)))
        for v in idxs:
            o=ops[v-32]
            ops[v-32]=ea.SSAOp('mul',v,tuple(at if s==operand else s for s in o.srcs))
    deps=[sum(s>=32 for s in o.srcs) for o in ops]
    children=[[] for o in ops]
    ready = [(priority[o.dest],o.dest) for i,o in enumerate(ops) if not deps[i]]
    heapq.heapify(ready)
    ordered=[]
    while ready:
        _,v=heapq.heappop(ready)
        ordered.append(ops[v-32])
        for c in children[v-32]:
            deps[c-32]-=1
            if not deps[c-32]:
                heapq.heappush(ready,(priority[c],c))
        if len(ordered)==1:
            # Populate once. All children point from a definition to a reader.
            for o in ops:
                for s in o.srcs:
                    if s>=32:
                        children[s-32].append(o.dest)
            for c in children[v-32]:
                deps[c-32]-=1
                if not deps[c-32]:
                    heapq.heappush(ready,(priority[c],c))
    assert len(ordered)==len(ops)
    return ea.canonicalize_ssa(ea.SSAProgram(ordered,pg.outputs))


def rank(trace, prices):
    n,b,e,w,_,_ = ea.extract_liveness_and_cliques(trace)
    m = len(trace.ops)
    return max(int(np.min(np.asarray(w)[:,None]*np.arange(1,9)*SCALE +
                      pref[np.minimum(e,len(pref)-1)]-pref[np.minimum(b,len(pref)-1)], axis=1).sum() -
                      np.arange(1,14,2) @ pref[-1,:7])
               for pref in prices)/SCALE


def main(args):
    pg,_=ea.parse_ir_to_ssa(Path(args.seed).read_text())
    products,adds,forest=collect(pg,args.cut)
    raw=np.loadtxt(args.prices,dtype=np.int64).reshape(-1,len(pg.ops)+2,8) if args.prices else []
    _,pr,sol=solve(pg,list(range(len(pg.ops))))
    prices=[pr,*raw]
    rng=random.Random(61)
    pairs=list(combinations(products,2))
    rng.shuffle(pairs)
    if args.pair:
        selection={frozenset(x) for x in args.pair}
        pairs=[(a,b) for a,b in pairs if frozenset((a,b)) in selection]
    seen=set()
    best=667
    checked=0
    for c,d in pairs:
        moves=[(x,y) for mx,x in products[c].items() for my,y in products[d].items()
               if min(mx,my)==4 and abs(x-y)<=args.distance]
        if not moves:
            continue
        pool=defaultdict(list)
        r1=[None,*recipes(len(adds[c])+1)]
        r2=[None,*recipes(len(adds[d])+1)]
        variants=[(a,b,s,t,m) for a in r1 for b in r2 for s in range(3) for t in range(8) for m in moves
                  if a is not None or b is not None or t]
        rng.shuffle(variants)
        for i,(a,b,slide,stage,move) in enumerate(variants[:args.samples]):
            p=generate(pg,c,d,products,adds,forest,a,b,slide,stage,move)
            if p is None:
                continue
            key=tuple(o.srcs for o in p.ops)
            if key in seen:
                continue
            seen.add(key)
            lb=rank(p,prices)
            pool[stage].append((lb,i,p))
        scores=[]
        for stage,group in pool.items():
            for lb,i,p in sorted(group,key=lambda row:row[:2])[:args.keep]:
                assignment,score,exact=ea.solve_tier_exact(p,max_tier=8,time_limit=1)
                checked+=1
                scores.append(score)
                if assignment is None or score>=best:
                    continue
                ir=ea.emit_ir_from_ssa(p,assignment)
                assert ea.verify_and_score_ir(ir)==score
                Path(args.output).write_text(ir)
                best=score
                print('best',score,'pair',c,d,'stage',stage,'exact',exact,'checked',checked,flush=True)
                if score<666:
                    return
        print('pair',c,d,'screened',sum(map(len,pool.values())),'exact_checked',len(scores),
              'best',min(scores,default=None),'total_exact',checked,flush=True)
    print('done',len(seen),checked,best,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('seed')
    p.add_argument('output')
    p.add_argument('--prices')
    p.add_argument('--pair',type=int,nargs=2,action='append')
    p.add_argument('--cut',type=int,default=50)
    p.add_argument('--distance',type=int,default=22)
    p.add_argument('--samples',type=int,default=260)
    p.add_argument('--keep',type=int,default=4)
    main(p.parse_args())

"""Exact integer dual screening on paths of a paired separator lattice."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import chain, combinations
import json
import random

import numpy as np
from scipy.optimize import linprog, linear_sum_assignment
from scipy.sparse import coo_matrix

from cut_paths import masks, vertices, full_output, initial, reads
from pairs import W, identity, ops, packets, serial_packets, allocate

N = len(reads)
Q = 10**7

@lru_cache(maxsize=None)
def bits(mask):
    result=[]
    while mask:
        low = mask & -mask
        result.append(low.bit_length()-1)
        mask ^= low
    return tuple(result)

def maximal(masks):
    cliques = []
    for mask in sorted(set(masks),key=lambda m:(-m.bit_count(),m)):
        if not any(mask&b==mask for b in cliques):
            cliques.append(mask)
    return tuple(cliques)

class Bounds:
    def __init__(self, tiers):
        self.tiers=tiers
        self.objective=np.repeat(reads,tiers)*np.tile(np.arange(1,tiers+1),N)
        self.eq=coo_matrix((np.ones(N*tiers),(np.repeat(np.arange(N),tiers),
                            np.arange(N*tiers))),shape=(N,N*tiers)).tocsc()

    @lru_cache(maxsize=8192)
    def price(self, cliques):
        cols=[]
        rows=[]
        caps=[]
        for mask in cliques:
            vs=bits(mask)
            for t in range(self.tiers):
                cap=2*t+1
                if len(vs)<=cap:
                    break
                rows.extend([len(caps)]*len(vs))
                cols.extend(v*self.tiers+t for v in vs)
                caps.append(cap)
        matrix=coo_matrix((np.ones(len(rows)),(rows,cols)),
                          shape=(len(caps),N*self.tiers)).tocsc()
        sol=linprog(self.objective,A_ub=matrix,b_ub=caps,A_eq=self.eq,b_eq=np.ones(N),
                    bounds=(0,None),method='highs')
        assert sol.success,sol.message
        prices=np.rint(np.maximum(0,-sol.ineqlin.marginals)*Q).astype(np.int64)
        reduced=self.objective*Q+matrix.T.astype(np.int64)@prices
        best=reduced.reshape(N,self.tiers).min(axis=1)
        # Every omitted more expensive tier has zero capacity price.
        best=np.minimum(best,np.asarray(reads)*(self.tiers+1)*Q)
        certificate=int(best.sum()-np.dot(prices,caps))
        with_omitted = np.column_stack((reduced.reshape(N,self.tiers),
                                         np.asarray(reads)*(self.tiers+1)*Q))
        return (certificate+Q-1)//Q,sol.x.reshape(N,self.tiers),with_omitted,int(np.dot(prices,caps))

def screen_state(mask, reduced, penalty, cutoff):
    """Reprice a single live clique, validating the assignment dual in integers."""
    vs = bits(mask)
    if not vs:
        return False
    n = len(vs)
    tiers = reduced.shape[1]
    count = np.asarray([2*t+1 for t in range(tiers-1)]+[n])
    columns = np.repeat(np.arange(tiers), count)
    local = reduced[list(vs)]
    r,c = linear_sum_assignment(local[:,columns])
    chosen = columns[c]
    used = np.bincount(chosen,minlength=tiers)
    # The assigned tier must minimize cost + price for each value.
    differences = local[r,chosen,None]-local[r]
    prices = np.zeros(tiers,dtype=np.int64)
    for _ in range(tiers):
        prices = np.maximum(prices,(prices[chosen,None]+differences).max(axis=0))
    prices[used<count]=0
    # Every nonnegative price gives a valid lower bound, regardless of
    # convergence or rounding in the assignment heuristic.
    total = (reduced.min(axis=1).sum() - local.min(axis=1).sum()
             + (local+prices).min(axis=1).sum() - count@prices - penalty)
    return total > cutoff*Q

def reachable(edges,end,allowed):
    good={end}
    for s,options in reversed(edges.items()):
        if s in allowed and any(t in good for _,t in options):
            good.add(s)
    if (0,0) not in good:
        return set()
    active={(0,0)}
    for s,options in edges.items():
        if s in active:
            active.update(t for _,t in options if t in good)
    return active

def run(order, region, target, lo, hi, cutoff, limit, bound, screen, gate_cuts, filter_span):
    pos0 = {g:i for i,g in enumerate(order)}
    left,right = order[:lo],order[hi:]
    bg = tuple(g for g in order[lo:hi] if g not in region)
    prefix = masks(left)[0][-1]
    tail = masks(right)[1][0] | full_output
    edges, cliques, end = vertices(region,bg,prefix,tail)
    fixed = []
    for outside,prior,latter in [(left,0,masks(order[lo:])[1][0]|full_output),
                                  (right,masks(order[:hi])[0][-1],full_output)]:
        complete,future = masks(outside)
        fixed.extend((initial|((prior|done)<<32)) & (latter|need)
                     for done,need in zip(complete,future))
    fixed=maximal(fixed)
    stats=Counter()
    stack=[set(edges)]
    weights=Counter()
    for p,q in target:
        weights[p]-=1
        weights[q]+=1
    maximum = sum(pos0[q]-pos0[p] for p,q in target)-1
    maximum -= sum(pos0[g]*weights[g] for g in chain(left,right))
    depths={s:lo+s[0].bit_count()+s[1] for s in edges}
    root=None
    while stack and stats['nodes']<limit:
        allowed=reachable(edges,end,stack.pop())
        stats['nodes']+=1
        if not allowed:
            stats['disconnected']+=1
            continue
        if filter_span:
            remaining = {end:0}
            for s, arcs in reversed(edges.items()):
                if s!=end and s in allowed:
                    remaining[s]=min(depths[s]*weights[g]+remaining[t]
                                     for g,t in arcs if t in remaining)
            spent = {(0,0):0}
            for s,arcs in edges.items():
                if s not in spent:
                    continue
                for g,t in arcs:
                    if t in allowed:
                        new = spent[s]+depths[s]*weights[g]
                        spent[t]=min(spent.get(t,new),new)
            restricted = {s for s in allowed if spent[s]+remaining[s]<=maximum}
            stats['span screened']+=len(allowed)-len(restricted)
            if not restricted:
                stats['span excluded']+=1
                continue
            allowed=restricted
        by_depth=defaultdict(list)
        for s in sorted(allowed):
            by_depth[s[0].bit_count()+s[1]].append(s)
        common=[]
        for states in by_depth.values():
            agreed=cliques[states[0]]
            for s in states[1:]:
                agreed &= cliques[s]
            common.append(agreed)
        if gate_cuts:
            before,after={},{}
            for s in allowed:
                for g,t in edges[s]:
                    if t in allowed:
                        before[g]=before.get(g,cliques[s])&cliques[s]
                        after[g]=after.get(g,cliques[t])&cliques[t]
            common.extend(before.values())
            common.extend(after.values())
        mandatory = maximal(chain(fixed,common))
        floor,assign,reduced,penalty = bound.price(mandatory)
        if root is None:
            root=floor
        if floor>cutoff:
            stats['dual excluded']+=1
            continue
        if screen:
            optional = {cliques[s] for s in allowed}
            bad = {m for m in optional
                   if not any(m&sup==m for sup in mandatory)
                   and screen_state(m,reduced,penalty,cutoff)}
            if bad:
                remaining = {s for s in allowed if cliques[s] not in bad}
                stats['states screened']+=len(allowed)-len(remaining)
                stack.append(remaining)
                continue
        # Group states by their live set. If a rank has one live set,
        # its constraint already appears among the mandatory cliques.
        splits=[]
        for depth,states in by_depth.items():
            groups=defaultdict(set)
            for s in states:
                groups[cliques[s]].add(s)
            if len(groups)>1:
                excess=max(max(float(sum(assign[list(bits(m)),t]))-(2*t+1),0.0)
                           for m in groups for t in range(bound.tiers))
                splits.append((-excess,len(groups),depth,groups,states))
        if splits:
            _,_,_,groups,states=min(splits,key=lambda x:x[:3])
            rest=allowed-set(states)
            stack.extend(rest|group for group in groups.values())
            stats['split']+=1
            continue
        # Every allowed path has the same clique set. Test that allocation
        # once, and look for a path that shortens the selected partial sums
        # only if the cost is competitive.
        state=(0,0)
        path=[]
        while state!=end:
            g,state=next((g,t) for g,t in edges[state] if t in allowed)
            path.append(g)
        trace=left+tuple(path)+right
        score,ir=allocate(trace,wide=True)
        if score is None:
            stats['allocation unresolved']+=1
        elif score>cutoff:
            stats['integer excluded']+=1
        else:
            best={end:(0,())}
            for s,arcs in reversed(edges.items()):
                if s!=end and s in allowed:
                    idx=lo+s[0].bit_count()+s[1]
                    best[s]=min((best[t][0]+idx*weights[g],(g,)+best[t][1])
                                for g,t in arcs if t in best)
            candidate=left+best[0,0][1]+right
            pos={g:i for i,g in enumerate(candidate)}
            if sum(pos[q]-pos[p] for p,q in target)<sum(pos0[q]-pos0[p] for p,q in target):
                stats['witness']+=1
                return root,stats,len(stack),(score,candidate)
            stats['span excluded']+=1
    return root,stats,len(stack),None

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--direction',choices=['advance','delay','meet'],default='advance')
    ap.add_argument('--filter-span',action='store_true')
    ap.add_argument('--gate-cuts',action='store_true')
    ap.add_argument('--bridge',action='store_true')
    ap.add_argument('--triple',action='store_true')
    ap.add_argument('--anchor')
    ap.add_argument('--screen',action='store_true')
    ap.add_argument('--stage',action='store_true')
    ap.add_argument('--pad',type=int,default=4)
    ap.add_argument('--count',type=int,default=24)
    ap.add_argument('--offset',type=int,default=0)
    ap.add_argument('--limit',type=int,default=150)
    ap.add_argument('--cutoff',type=int,default=664)
    ap.add_argument('--name',default='dual')
    args=ap.parse_args()
    bounds=Bounds(8)
    rng=random.Random(230)
    order = identity
    if args.anchor:
        from pathlib import Path
        anchor = Path(args.anchor).read_text()
        order=tuple(json.loads(anchor)['order']) if anchor.lstrip().startswith('{') else tuple(map(int,anchor.split()))
        assert sorted(order)==list(identity)
        assert allocate(order,wide=True)[0] is not None
    pos={g:i for i,g in enumerate(order)}
    items=list(serial_packets(order) if args.direction=="meet" else packets(order,args.direction))
    if args.triple:
        extended={}
        for a,b in combinations(items,2):
            s=a[0]
            if s!=b[0] or len(a[1]&b[1])!=2 or len(a[1]|b[1])!=6:
                continue
            region=a[1]|b[1]
            key=s,tuple(sorted(region))
            extended[key]=(s,region, sorted(set(a[2]+b[2])), [],
                           min(pos[g] for g in region),max(pos[g] for g in region))
        items=list(extended.values())
    if args.bridge:
        expanded = {}
        for s, region, targets, separator, first, last in items:
            if s!=94 or not (region & {106,125,131}):
                continue
            # Free the staged B values touched by both branches plus
            # the last competing B[3,1] read where it borders C[3,0].
            staged_b={g for j in region for g in range(96,128)
                       if ops[g].code=='copy' and ops[g].dest in ops[j].srcs}
            for extras in (staged_b,staged_b|{121,122}):
                grown=region|extras
                key=tuple(sorted(grown))
                expanded[key]=(s,grown,targets,separator,
                               min(pos[g] for g in grown),max(pos[g] for g in grown))
        items=list(expanded.values())
    items.sort(key=lambda r:(-len(r[2]),-sum(pos[q]-pos[p] for p,q in r[2]),rng.random()))
    for s,region,target,separator,first,last in items[args.offset:args.offset+args.count]:
        if args.stage:
            region=region|{s}
            first=min(first,pos[s])
            last=max(last,pos[s])
        lo,hi=max(0,first-args.pad),min(len(ops),last+1+args.pad)
        floor,stats,pending,witness=run(order,region,target,lo,hi,args.cutoff,args.limit,bounds,args.screen,args.gate_cuts,args.filter_span)
        print(dict(region=sorted(region),window=(lo,hi),shared=s,target=target,
                   root_floor=floor,pending=pending,**stats),flush=True)
        if witness:
            score,order=witness
            score,ir=allocate(order,wide=True)
            (W/f'{args.name}.json').write_text(json.dumps(dict(order=order,score=score,
                    region=sorted(region),target=target,shared=s,window=(lo,hi))))
            (W/f'{args.name}.ir').write_text(ir)
            break
    print('CACHE',bounds.price.cache_info(),flush=True)

if __name__=='__main__':
    main()

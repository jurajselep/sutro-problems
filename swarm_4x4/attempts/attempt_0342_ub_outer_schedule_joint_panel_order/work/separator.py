"""Exact single-seam schedule search using lazy separators of overloaded cuts."""
import argparse
from collections import Counter, defaultdict
import sys
import time

from ortools.sat.python import cp_model
import probe

sys.path.insert(0,str(next(probe.ROOT.glob("attempts/attempt_0251*/work"))))
from storage_dual import install_bound


def live_graph(lo, hi, left, right, precedence, targets, min_gain, cross):
    n,birth,end,reads,_,peak = probe.a.extract_liveness_and_cliques(probe.base)

    def bit(i):
        return 1 << (i-lo) if lo <= i < hi else 0

    dependency = [sum(bit(j) for j in probe.deps[i]) for i in range(lo,hi)]
    for i,j in precedence:
        if lo <= i < hi and lo <= j < hi:
            dependency[j-lo] |= bit(i)
        elif i >= hi or j < lo:
            assert i < j, (i,j)

    def fixed(cut):
        return sum(1<<v for v in range(n) if birth[v] <= cut < end[v])

    entry = fixed(lo)
    readers = defaultdict(int)
    for i in range(lo,hi):
        for s in set(probe.ops[i].srcs):
            readers[s] |= bit(i)
    dying = [(1<<v,mask) for v,mask in readers.items() if end[v] <= hi]
    births = [1<<probe.ops[i].dest for i in range(lo,hi)]
    deadlines = defaultdict(list)
    for tag in targets:
        users = probe.uses[tag]
        if lo+min_gain <= max(users) < hi:
            deadlines[max(users)-min_gain+1-lo].append(sum(bit(i) for i in set(users)))
    sides = {i:s for s,group in enumerate((left,right)) for i in group}
    before = tuple(sides[i] for i in range(lo) if i in sides)
    after = tuple(sides[i] for i in range(hi,len(probe.ops)) if i in sides)
    initial = (0,before[-1] if before else -1,
               min(2,sum(a!=b for a,b in zip(before,before[1:]))),False)

    def traverse(last, turns, sequence):
        for side in sequence:
            turns = min(2,turns+int(last>=0 and side!=last))
            last = side
        return last,turns

    finish = (1<<(hi-lo))-1
    layer = [{initial}]
    edges = {}
    for depth in range(1,hi-lo+1):
        next_layer = set()
        for node in sorted(layer[-1]):
            mask,last,turns,released = node
            options = finish ^ mask
            children = []
            while options:
                move = options & -options
                options ^= move
                idx = move.bit_length()-1
                if dependency[idx] & ~mask:
                    continue
                newmask = mask | move
                now_side = sides.get(idx+lo)
                newlast,newturns = traverse(last,turns,() if now_side is None else (now_side,))
                newrelease = released or any(need & ~newmask == 0 for need in deadlines[depth])
                if not newrelease and depth >= max(deadlines,default=0):
                    continue
                if newmask == finish and traverse(newlast,newturns,after)[1] < cross:
                    continue
                child = (newmask,newlast,newturns,newrelease)
                children.append(child)
                next_layer.add(child)
            edges[node] = children
        layer.append(next_layer)
    for depth in range(hi-lo-1,-1,-1):
        for node in layer[depth]:
            edges[node] = [child for child in edges[node] if child in layer[depth+1]]
        layer[depth] = {node for node in layer[depth] if edges[node]}
    masks = {node[0] for nodes in layer for node in nodes}
    live = {}
    for mask in masks:
        clique = entry
        for idx,born in enumerate(births):
            if mask>>idx&1:
                clique |= born
        for val,need in dying:
            if need & ~mask == 0:
                clique &= ~val
        live[mask] = clique
    outside = {fixed(c) for c in range(len(probe.ops)+1) if c <= lo or c >= hi}
    maximal = []
    for cl in sorted(outside,key=lambda cl:(-cl.bit_count(),cl)):
        if not any(cl & prev == cl for prev in maximal):
            maximal.append(cl)
    peak = max([peak,*(cl.bit_count() for cl in live.values())])
    return initial,layer,edges,live,maximal,peak,reads


def values(mask):
    while mask:
        v = mask & -mask
        mask ^= v
        yield v.bit_length()-1


def solve(args):
    lo,hi = args.window
    left,right = probe.panels[args.seam:args.seam+2]
    targets = [tag for tag in probe.uses if tag[0] == args.matrix
               and sum(probe.ops[i].code == 'mul' for i in probe.uses[tag]) == 4]
    if args.target:
        targets = [(args.matrix,*args.target)]
    start = time.monotonic()
    initial,layer,edges,live,fixed,peak,reads = live_graph(
        lo,hi,left,right,args.before,targets,args.gain,2)
    print('GRAPH',args.seam,args.window,args.cap, [len(i) for i in layer],
          'unique cliques',len(set(live.values())),flush=True)
    if not layer[0]:
        print('INFEASIBLE no eligible schedule',flush=True)
        return
    tiers = (peak+2)//2
    model = cp_model.CpModel()
    x = {v:[model.new_bool_var(f'x{v}_{t}') for t in range(tiers)]
         for v in range(len(reads))}
    for row in x.values():
        model.add_exactly_one(row)
    cost = sum((t+1)*w*x[v][t] for v,w in enumerate(reads) for t in range(tiers))
    model.add(cost <= args.cap)
    for clique in fixed:
        for t in range(min(tiers,clique.bit_count()//2)):
            model.add(sum(x[v][t] for v in values(clique)) <= 2*t+1)
    if not install_bound(model,x,reads,fixed,tiers,args.cap):
        print('INFEASIBLE fixed cuts',flush=True)
        return

    feasible = {}
    seen = set()
    round_no = 0
    while time.monotonic()-start < args.seconds:
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 1
        solver.parameters.random_seed = 342
        solver.parameters.max_time_in_seconds = max(.01,args.seconds-(time.monotonic()-start))
        status = solver.solve(model)
        if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
            print('STATUS',solver.status_name(status),'rounds',round_no,'reified',len(feasible),flush=True)
            return
        assigned = [next(t for t,b in enumerate(row) if solver.value(b)) for row in x.values()]
        tier_masks = [0]*tiers
        for v,t in enumerate(assigned):
            tier_masks[t] |= 1<<v
        overload = {cl for cl in set(live.values())
                    if any((mask & cl).bit_count()>2*t+1 for t,mask in enumerate(tier_masks))}
        frontier = {initial:None}
        parent = dict(frontier)
        barriers = set()
        for _ in range(hi-lo):
            following = {}
            for node in frontier:
                for child in edges[node]:
                    cl = live[child[0]]
                    if cl in overload:
                        barriers.add(cl)
                    else:
                        following[child] = node
            parent.update(following)
            frontier = following
            if not frontier:
                break
        if frontier:
            node = next(iter(frontier))
            order = []
            while node != initial:
                prior = parent[node]
                order.append(lo+(node[0]^prior[0]).bit_length()-1)
                node = prior
            order = probe.identity[:lo]+tuple(reversed(order))+probe.identity[hi:]
            assert probe.release(order)
            assert all(order.index(d)<order.index(i) for i in order for d in probe.deps[i])
            p = probe.trace(order)
            n,b,e,w,*_ = probe.a.extract_liveness_and_cliques(p)
            mapped = [assigned[v]+1 for v in [*range(32),*(probe.ops[i].dest for i in order)]]
            ir = probe.a.emit_ir_from_ssa(p,probe.a.color_tiers_fast(n,b,e,w,mapped))
            score = probe.a.verify_and_score_ir(ir)
            assert score == solver.value(cost) <= args.cap
            label = f'lazy-{args.seam}-{args.cap}'
            (probe.WORK/f'{label}.ir').write_text(ir)
            (probe.WORK/f'{label}.order').write_text(' '.join(map(str,order))+'\n')
            print('WITNESS',score,probe.release(order),'rounds',round_no,flush=True)
            return
        # Any successful path must traverse a clique just outside the reachable set.
        # Keep only minimal live sets, since feasibility of a superset implies feasibility below.
        minimal = []
        for cl in sorted(barriers,key=lambda cl:(cl.bit_count(),cl)):
            if not any(prev & cl == prev for prev in minimal):
                minimal.append(cl)
        key = tuple(minimal)
        assert key and key not in seen
        seen.add(key)
        for cl in minimal:
            if cl in feasible:
                continue
            enabled = model.new_bool_var(f'allow{cl}')
            feasible[cl] = enabled
            for t in range(min(tiers,cl.bit_count()//2)):
                model.add(sum(x[v][t] for v in values(cl)) <= 2*t+1).only_enforce_if(enabled)
        model.add_bool_or([feasible[cl] for cl in minimal])
        round_no += 1
        if round_no <= 5 or round_no % 20 == 0:
            print('SEPARATOR',round_no,len(barriers),len(minimal),len(feasible),flush=True)
    print('STATUS time budget','rounds',round_no,'reified',len(feasible),flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('seam',type=int)
    ap.add_argument('--window',type=int,nargs=2,required=True)
    ap.add_argument('--matrix',choices=('A','B'),default='A')
    ap.add_argument('--target',type=int,nargs=2)
    ap.add_argument('--before',type=int,nargs=2,action='append',default=[])
    ap.add_argument('--gain',type=int,default=1)
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--seconds',type=float,default=45)
    solve(ap.parse_args())

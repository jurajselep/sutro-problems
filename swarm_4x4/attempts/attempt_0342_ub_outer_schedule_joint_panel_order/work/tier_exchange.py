"""Look for an eligible mixed path under budget-neutral tier exchanges."""
import argparse
from collections import Counter
from itertools import combinations
import random
import time

import probe
from separator import live_graph

def run(args):
    rng = random.Random(342)
    _,_,_,reads,_,_ = probe.a.extract_liveness_and_cliques(probe.base)
    incumbent = tuple(probe.a.addr_cost(probe.addresses[v])-1 for v in range(len(reads)))
    tiers = max(incumbent)+1
    frozen_masks = [sum(1<<v for v,t in enumerate(incumbent) if t==s) for s in range(tiers)]
    base_score = sum(w*(t+1) for w,t in zip(reads,incumbent))
    best = (float('inf'),0)
    for seam in args.seams:
        start = time.monotonic()
        left,right = probe.panels[seam:seam+2]
        lo = max(left[0],left[-1]-7)
        hi = min(len(probe.ops),right[-1]+1)
        while hi < len(probe.ops) and probe.ops[hi].code == 'add' and hi-lo<21:
            hi += 1
        hi = min(hi,lo+22)
        all_targets = [tag for tag,users in probe.uses.items()
                       if sum(probe.ops[i].code == 'mul' for i in users) == 4]
        root,layer,edges,live,fixed,peak,_ = live_graph(lo,hi,left,right,[],all_targets,1,2)
        print('GRAPH',seam,lo,hi,sum(map(len,layer)),len(set(live.values())),flush=True)
        if not layer[0]:
            continue

        # Swaps involving the boundary tend to affect more local cliques.
        local = set(i for i in range(lo,hi))
        affected = {probe.ops[i].dest for i in local}
        affected.update(v for i in local for v in probe.ops[i].srcs)
        changes = [()]
        for u,v in combinations(range(len(reads)),2):
            if not ({u,v} & affected):
                continue
            p,q = incumbent[u],incumbent[v]
            if p == q:
                continue
            if (q-p)*(reads[u]-reads[v]) <= 0:
                changes.append(((u,q),(v,p)))
        for u in sorted(affected):
            changes.extend(((u,t),) for t in range(incumbent[u]))
        rng.shuffle(changes)
        counts = Counter()

        def attempt(changes):
            assigned = list(incumbent)
            masks = frozen_masks.copy()
            used = set()
            for v,t in changes:
                if v in used:
                    return None
                used.add(v)
                masks[assigned[v]] ^= 1<<v
                masks[t] ^= 1<<v
                assigned[v] = t
            changed = [t for t in range(tiers) if masks[t]!=frozen_masks[t]]
            for t in changed:
                if any((cl&masks[t]).bit_count()>2*t+1 for cl in fixed):
                    return None
            counts['fixed-feasible'] += 1
            fits = {}
            def allowed(cl):
                if cl not in fits:
                    fits[cl] = all((cl&mask).bit_count()<=2*t+1 for t,mask in enumerate(masks))
                return fits[cl]
            step = {root:None}
            parent = dict(step)
            for _ in range(hi-lo):
                step = {child:node for node in step for child in edges[node] if allowed(live[child[0]])}
                parent.update(step)
                if not step:
                    break
            if not step:
                return None
            node = min(step)
            moved = []
            while node != root:
                prev = parent[node]
                moved.append(lo+(node[0]^prev[0]).bit_length()-1)
                node = prev
            counts['path-feasible'] += 1
            order = probe.identity[:lo]+tuple(reversed(moved))+probe.identity[hi:]
            p = probe.trace(order)
            n,b,e,w,*_ = probe.a.extract_liveness_and_cliques(p)
            mapped = [assigned[v]+1 for v in [*range(32),*(probe.ops[i].dest for i in order)]]
            ir = probe.a.emit_ir_from_ssa(p,probe.a.color_tiers_fast(n,b,e,w,mapped))
            score = probe.a.verify_and_score_ir(ir)
            assert score == sum(w*(t+1) for w,t in zip(reads,assigned)) <= base_score
            return order,ir,score

        for move in changes:
            counts['tested'] += 1
            found = attempt(move)
            if found is not None:
                order,ir,score = found
                release = probe.release(order)
                merit = score,-max(old-new for _,old,new in release)
                if merit < best:
                    best = merit
                    (probe.WORK/'exchange.ir').write_text(ir)
                    (probe.WORK/'exchange.order').write_text(' '.join(map(str,order))+'\n')
                    print('WITNESS',seam,lo,hi,score,release,move,flush=True)
            if time.monotonic()-start > args.seconds:
                break
        print('DONE',seam,counts,flush=True)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('seams',nargs='+',type=int)
    ap.add_argument('--seconds',type=float,default=10)
    run(ap.parse_args())

"""Sample schedules that move an input's final product across one panel cut."""
import argparse
from collections import Counter
from itertools import combinations
import random
import time

from merge import W, ea, base, ops, groups, topological, released

def stable_merges(left,right):
    for places in combinations(range(8),4):
        a,b = iter(left),iter(right)
        yield tuple(next(a if i in places else b) for i in range(8))

def sparse_swaps(left,right):
    columns = left+right
    for a in range(4):
        for b in range(4,8):
            crossed = columns[:]
            crossed[a],crossed[b] = crossed[b],crossed[a]
            yield tuple(crossed)

def main(seconds):
    rng = random.Random(108)
    windows = {}
    seeds = {}
    for p,(left,right) in enumerate(zip(groups,groups[1:])):
        lo = left[0] - (left[0]>0 and ops[left[0]-1].code == 'copy')
        hi = groups[p+2][0] if p+2<len(groups) else len(ops)
        if hi>right[-1]+1 and ops[hi-1].code == 'copy':
            hi -= 1
        windows[p] = (lo,hi)
        patterns = {*stable_merges(left,right),*sparse_swaps(left,right)}
        patterns.discard(tuple(left+right))
        seeds[p] = [(products,topological(lo,hi,products,policy))
                    for products in sorted(patterns) for policy in ('original','staged','eager')]
    states = [(panel,products,order) for panel,items in seeds.items() for products,order in items]
    rng.shuffle(states)
    seen = set()
    stats = Counter()
    best=10**9
    deadline=time.monotonic()+seconds
    # Retain complete scored states close to the best, then vary the position
    # of one staging or reduction operation within the same crossing window.
    pool=[]
    iteration=0
    while time.monotonic()<deadline:
        iteration+=1
        if pool and (not states or rng.random()<.8):
            panel,products,anchor = rng.choice(pool)
            lo,hi=windows[panel]
            movable = [i for i in range(lo,hi) if ops[anchor[i]].code != 'mul']
            src=rng.choice(movable)
            dst=rng.randrange(lo,hi)
            order=anchor[:]
            order.insert(dst,order.pop(src))
            ready=set(range(32)) | {ops[i].dest for i in order[:lo]}
            for i in order[lo:hi]:
                if not ready.issuperset(ops[i].srcs):
                    break
                ready.add(ops[i].dest)
            else:
                src=None
            if src is not None:
                continue
        elif states:
            panel,products,order=states.pop()
        else:
            break
        key=tuple(order)
        if key in seen:
            continue
        release=released(order)
        if not release:
            continue
        seen.add(key)
        trace=ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order],base.outputs))
        assignment,score,exact=ea.solve_tier_exact(trace,max_tier=7,time_limit=.65)
        if not assignment:
            assignment,score,exact=ea.solve_tier_exact(trace,max_tier=7,time_limit=3)
        stats['optimal' if exact else 'unresolved']+=1
        if assignment:
            ir=ea.emit_ir_from_ssa(trace,assignment)
            assert ea.verify_and_score_ir(ir)==score
            stats[score]+=1
            if score<=min(best+1,670):
                pool.append((panel,products,order))
                if len(pool)>600:
                    pool.pop(rng.randrange(len(pool)))
            if score<best:
                best=score
                (W/'evacuate_best.ir').write_text(ir)
                (W/'evacuate_order.txt').write_text(' '.join(map(str,order))+'\n')
                print('best',score,'boundary',panel,'products',products,'release',release,
                      'optimal',exact,flush=True)
        if len(seen)%200==0:
            print('progress',len(seen),'best',best,'pool',len(pool),'seeds left',len(states),flush=True)
    print('done',iteration,len(seen),'best',best,'optimal',stats['optimal'],
          'unresolved',stats['unresolved'],'ties',stats[665],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seconds',type=int,default=175)
    main(p.parse_args().seconds)

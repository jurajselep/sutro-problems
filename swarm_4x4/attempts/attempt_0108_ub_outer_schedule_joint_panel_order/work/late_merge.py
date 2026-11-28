"""Enumerate legal finalization placements for the late boundary-14 crossing."""
import argparse
from collections import Counter
from itertools import combinations
import random
import time

from merge import W, ea, ops, base, groups, topological, released, index

def run(seconds):
    p = 14
    left,right = groups[p:p+2]
    lo,hi = left[0]-1,len(ops)
    original_region = tuple(range(lo,hi))
    seed = topological(lo,hi,[*left[:3],right[0],left[3],*right[1:]],'original')
    keep_products = tuple(i for i in seed[lo:hi] if ops[i].code=='mul')
    deps = {i: {index[v] for v in ops[i].srcs if index.get(v,-1)>=lo}
            for i in original_region}
    rng=random.Random(108)
    stats=Counter()
    best=10**9
    seen=set()
    pool=[tuple(seed[lo:hi])]
    deadline=time.monotonic()+seconds
    while time.monotonic()<deadline:
        parent=rng.choice(pool)
        permitted = [i for i in original_region if ops[i].code != 'mul']
        moved = rng.sample(permitted,rng.choices([1,2,3,4],[2,4,2,1])[0])
        remainder = [i for i in parent if i not in moved]
        for i in moved:
            remainder.insert(rng.randrange(len(remainder)+1),i)
        order=tuple(remainder)
        if order in seen:
            continue
        defined=set()
        for i in order:
            if not deps[i]<=defined:
                break
            defined.add(i)
        if len(defined)!=len(order):
            continue
        assert tuple(i for i in order if ops[i].code=='mul')==keep_products
        full = [*range(lo),*order]
        release=released(full)
        if not any(tag==('A',2,3) for tag,_,_ in release):
            continue
        seen.add(order)
        trace=ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in full],base.outputs))
        placement,score,exact=ea.solve_tier_exact(trace,max_tier=7,time_limit=.7)
        if not placement:
            placement,score,exact=ea.solve_tier_exact(trace,max_tier=7,time_limit=2)
        stats['optimal' if exact else 'unresolved']+=1
        if placement:
            ir=ea.emit_ir_from_ssa(trace,placement)
            assert ea.verify_and_score_ir(ir)==score
            stats[score]+=1
            if score<=min(668,best+2):
                pool.append(order)
                if len(pool)>200:
                    pool.pop(rng.randrange(1,len(pool)))
            if score<best:
                best=score
                (W/'late_best.ir').write_text(ir)
                (W/'late_order.txt').write_text(' '.join(map(str,full))+'\n')
                print('best',score,'release',release,'order',order,flush=True)
        if len(seen)%200==0:
            print('progress',len(seen),'best',best,'pool',len(pool),flush=True)
    print('done',len(seen),'best',best,'optimal',stats['optimal'],'unresolved',
          stats['unresolved'],'ties',stats[665],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seconds',type=int,default=90)
    run(p.parse_args().seconds)

"""Pass selected rows through both columns while other rows stay column-major."""
import argparse
from collections import Counter
from itertools import combinations, permutations
import random
import time

from merge import W, ea, base, ops, sem, groups, topological, released

def patterns(left,right):
    def row(i):
        return sem[ops[i].dest][1]//4
    columns = [{row(i):i for i in panel} for panel in (left,right)]
    for width in (1,2,3):
        for rows in combinations(range(4),width):
            for order in permutations(rows):
                outside = [[i for i in panel if row(i) not in rows] for panel in (left,right)]
                for sides in ((0,1),(1,0)):
                    row_major = [columns[side][r] for r in order for side in sides]
                    for a,b in (outside,outside[::-1]):
                        yield row_major+a+b
                        yield a+row_major+b
                        yield a+b+row_major

def run(seconds):
    rng = random.Random(108)
    tasks = []
    for g,(left,right) in enumerate(zip(groups,groups[1:])):
        lo = left[0] - (left[0]>0 and ops[left[0]-1].code=='copy')
        hi = groups[g+2][0] if g+2<len(groups) else len(ops)
        if hi>right[-1]+1 and ops[hi-1].code=='copy':
            hi -= 1
        for products in patterns(left,right):
            # Require an actual contraction crossing, not a within-panel row permutation.
            if max(products.index(i) for i in left) < min(products.index(i) for i in right):
                continue
            for policy in ('original','staged','eager'):
                tasks.append((g,lo,hi,products,policy))
    rng.shuffle(tasks)
    seen = set()
    stats = Counter()
    best = 10**9
    deadline=time.monotonic()+seconds
    for g,lo,hi,products,policy in tasks:
        if time.monotonic()>=deadline:
            break
        order=topological(lo,hi,products,policy)
        key=tuple(order)
        if key in seen:
            continue
        release=released(order)
        if not release:
            continue
        seen.add(key)
        trace=ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order],base.outputs))
        allocation,score,exact=ea.solve_tier_exact(trace,max_tier=7,time_limit=.7)
        if not allocation:
            allocation,score,exact=ea.solve_tier_exact(trace,max_tier=7,time_limit=2)
        stats['optimal' if exact else 'unresolved']+=1
        if allocation:
            ir=ea.emit_ir_from_ssa(trace,allocation)
            assert ea.verify_and_score_ir(ir)==score
            stats[score]+=1
            if score<best:
                best=score
                (W/'strip_best.ir').write_text(ir)
                (W/'strip_order.txt').write_text(' '.join(map(str,order))+'\n')
                print('best',score,'boundary',g,'products',products,'policy',policy,
                      'release',release,'optimal',exact,flush=True)
        if len(seen)%400==0:
            print('progress',len(seen),'best',best,flush=True)
    print('done',len(seen),'best',best,'optimal',stats['optimal'],
          'unresolved',stats['unresolved'],'ties',stats[665],flush=True)

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seconds',type=int,default=160)
    run(p.parse_args().seconds)

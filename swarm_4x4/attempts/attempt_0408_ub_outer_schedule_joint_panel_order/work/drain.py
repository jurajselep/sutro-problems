"""Exhaustively retime copies and additions for the mixed final product stripe."""
from argparse import ArgumentParser
from functools import lru_cache

from panel import WORK, identity, ops, parents, products, scan, uses

def orders(lo, hi, advance, want_count):
    skeleton = [i for i in map(int, (WORK/"tail.order").read_text().split())
                if i in products and lo<=i<hi]
    needs = [set(p for p in parents[i] if lo<=p<hi) for i in range(lo,hi)]
    for a,b in zip(skeleton,skeleton[1:]):
        needs[b-lo].add(a)
    required = [sum(1<<(j-lo) for j in deps) for deps in needs]
    deadlines = {}
    for target in (("A",1,3),("A",2,3)):
        target_uses = uses[target]
        deadline = max(target_uses)-advance
        for i in target_uses:
            if lo <= i < hi:
                deadlines[i] = min(deadlines.get(i,hi),deadline)
            else:
                assert i<=deadline
    full = (1<<(hi-lo))-1
    def next_ops(done):
        pos = lo+done.bit_count()
        if any(pos>latest and not (done>>(i-lo)&1) for i,latest in deadlines.items()):
            return
        choices = full ^ done
        while choices:
            bit = choices & -choices
            choices ^= bit
            j = bit.bit_length()-1
            if required[j] & ~done == 0:
                yield lo+j, done|bit

    @lru_cache(None)
    def count(done):
        if done == full:
            return 1
        return sum(count(updated) for _,updated in next_ops(done))
    print("ORDER COUNT",count(0),"STATES",count.cache_info().currsize,flush=True)

    def visit(done, prefix):
        if done==full:
            yield (lo,hi,prefix), identity[:lo]+prefix+identity[hi:]
        else:
            for i,updated in next_ops(done):
                if count(updated):
                    yield from visit(updated,prefix+(i,))
    if not want_count:
        yield from visit(0,())

if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("lo",type=int)
    parser.add_argument("hi",type=int)
    parser.add_argument("--advance",type=int,default=2)
    parser.add_argument("--count",action="store_true")
    args = parser.parse_args()
    scan(orders(args.lo,args.hi,args.advance,args.count),f"drain-{args.lo}-{args.hi}")

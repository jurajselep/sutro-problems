"""Replay integer-price bounds for a fixed mixed tail product order.

Split only reduction placement around the same seam and score both orientations
with all tiers. This gives a lower bound for every completion in each branch.
"""
import argparse
from collections import Counter
from functools import lru_cache
from types import SimpleNamespace

from cutoff import cliques, price, windows_graph
from panel import WORK, alloc, base, products

def run(lo, hi, cap):
    n,birth,end,reads,_,peak = alloc.extract_liveness_and_cliques(base)
    trace = SimpleNamespace(n=n,birth=birth,end=end,reads=reads,pg=base,m=len(base.ops))
    # Inside the window at most hi-lo new values can augment the entry frontier.
    bound = max(peak, sum(b<=lo<e for b,e in zip(birth,end))+hi-lo)
    tiers = (bound+2)//2
    caps = [2*t-1 for t in range(1,tiers+1)]
    order = list(map(int,(WORK/"tail.order").read_text().split()))
    skeleton = [i for i in order if i in products and lo<=i<hi]
    precedence = tuple(zip(skeleton,skeleton[1:]))
    relations = [(126,130), (130,125), (126,131), (130,132), (133,134), (135,136)]
    relations = [pair for pair in relations if all(lo<=i<hi for i in pair)]

    @lru_cache(maxsize=512)
    def priced(rows):
        return price(reads,{row:caps for row in rows})[0]

    counters = Counter()
    def visit(prefix, level):
        graph = windows_graph(trace,lo,hi,precedence+prefix)
        if graph is None:
            counters["cyclic"] += 1
            return
        rows = tuple(sorted(cliques(graph)))
        floor = priced(rows)
        print(prefix,floor/1024,flush=True)
        if floor > 1024*cap:
            counters["excluded"] += 1
            return
        if level == len(relations):
            counters["open"] += 1
            return
        pair = relations[level]
        visit(prefix+(pair,),level+1)
        visit(prefix+(pair[::-1],),level+1)

    visit((),0)
    print("DONE",dict(counters),priced.cache_info(),flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("lo",type=int)
    ap.add_argument("hi",type=int)
    ap.add_argument("cap",type=int)
    args = ap.parse_args()
    run(args.lo,args.hi,args.cap)

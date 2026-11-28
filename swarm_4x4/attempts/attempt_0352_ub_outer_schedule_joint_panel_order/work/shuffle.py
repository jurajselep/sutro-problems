"""Stable complement / arbitrary connected-region shuffles, scored by cut liveness."""
import argparse
from collections import Counter
from functools import lru_cache
import heapq
import json
import math
from pathlib import Path
import random
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next(SWARM.glob('attempts/attempt_0075*/work'))))
import exact_alloc as ea

def mask(items):
    return sum(1 << i for i in set(items))

def members(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit

class Trace:
    def __init__(self, source):
        self.pg, addresses = ea.parse_ir_to_ssa(source)
        self.ops = self.pg.ops
        self.n = len(self.ops)
        self.order = tuple(range(self.n))
        self.prod = {op.dest: i for i, op in enumerate(self.ops)}
        self.sem = ea.decompile_semantics(self.pg)
        self.source = [mask(op.srcs) for op in self.ops]
        self.dest = [1 << op.dest for op in self.ops]
        self.pred = [mask(self.prod[v] for v in op.srcs if v in self.prod) for op in self.ops]
        self.succ = [mask(i for i, p in enumerate(self.pred) if p & (1 << j)) for j in self.order]
        self.neighbors = [p | s for p, s in zip(self.pred, self.succ)]
        self.out = mask(self.pg.outputs)
        self.tier_masks = [mask(v for v,a in addresses.items() if ea.addr_cost(a)==t)
                           for t in range(1, 9)]
        _, birth, end, _, _, _ = ea.extract_liveness_and_cliques(self.pg)
        self.live = [mask(v for v in addresses if birth[v] <= g < end[v])
                     for g in range(self.n+1)]
        self.targets = [(i, j) for i in self.order for j in members(self.succ[i])
                        if self.ops[i].code == 'add' and j-i >= 7]
        self.base = (1 << 32) - 1

    def boundary_at(self, region, cut):
        external = 0
        for i in members(region):
            external |= self.source[i]
        internal = mask(self.ops[i].dest for i in members(region))
        return (external & ~internal) & self.live[cut]

    def regions(self, endpoint, other, rng, samples, size, radius):
        allowed = mask(i for i in self.order if i != other and abs(i-endpoint) <= radius)
        seed = 1 << endpoint
        stack = [seed]
        seen = {seed}
        while stack:
            r = stack.pop()
            choices = 0
            for i in members(r):
                choices |= self.neighbors[i]
            if r != seed:
                yield r
            if r.bit_count() < min(size, 3):
                for i in members(choices & allowed & ~r):
                    nxt = r | (1 << i)
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
        for _ in range(samples):
            r = seed
            for _ in range(rng.randint(1,size-1)):
                choices = 0
                for i in members(r):
                    choices |= self.neighbors[i]
                choices = tuple(members(choices & allowed & ~r))
                if not choices:
                    break
                r |= 1 << rng.choice(choices)
            if r not in seen:
                seen.add(r)
                yield r

    def shuffles(self, region, endpoint, other, cut, beam, radius, weights):
        gates = tuple(members(region))
        # Restrict the affected window while allowing each gate its own insertion gap.
        left = max(0,min(gates)-radius)
        right = min(self.n,max(gates)+1+radius)
        rest = tuple(i for i in range(left,right) if not (region >> i & 1))
        pred = self.pred
        prefix = [(1 << left)-1]
        born = [self.base | mask(self.ops[i].dest for i in range(left))]
        for i in rest:
            prefix.append(prefix[-1] | (1 << i))
            born.append(born[-1] | self.dest[i])
        unread = [self.out | mask(v for i in range(right,self.n) for v in self.ops[i].srcs)]
        for i in reversed(rest):
            unread.append(unread[-1] | self.source[i])
        unread.reverse()
        full = (1 << len(gates))-1
        selected = [0]*(full+1)
        produced = [0]*(full+1)
        remaining = [0]*(full+1)
        for s in range(1, full+1):
            bit = s & -s
            i = gates[bit.bit_length()-1]
            selected[s] = selected[s ^ bit] | (1 << i)
            produced[s] = produced[s ^ bit] | self.dest[i]
            remaining[s] = remaining[s ^ bit] | self.source[i]
        target = self.dest[min(endpoint,other)]
        advance = endpoint > other

        @lru_cache(None)
        def charge(j,s):
            live = (born[j] | produced[s]) & (unread[j] | remaining[full ^ s])
            overflow = [max(0,(live & m).bit_count()-(2*t-1))
                        for t,m in enumerate(self.tier_masks,1)]
            cost = sum(w*x*x for w,x in zip(weights,overflow))
            return cost, bool(live & target)

        queue = {(0,0): [(0,0,0,())]}
        for depth in range(right-left):
            nxt = {}
            gap = left+depth
            for (j,s), paths in queue.items():
                ready = prefix[j] | selected[s]
                options = [(gates[b],j,s | (1 << b)) for b in members(full ^ s)]
                if j < len(rest):
                    options.append((rest[j],j+1,s))
                for i,k,r in options:
                    if pred[i] & ~ready or (i in gates and abs(gap-i) > radius):
                        continue
                    if i == endpoint and (gap >= cut if advance else gap < cut):
                        continue
                    dp,ds = charge(k,r)
                    bucket = nxt.setdefault((k,r),[])
                    bucket.extend((p+dp,l+ds,d+abs(i-gap),order+(i,))
                                  for p,l,d,order in paths)
            queue = {k:heapq.nsmallest(beam,v) for k,v in nxt.items()}
            if not queue:
                return
        for pressure, _, drift, order in queue.get((len(rest),full),[]):
            merged = self.order[:left]+order+self.order[right:]
            p,q = sorted((endpoint,other))
            span = merged.index(q) - merged.index(p)
            if span < q-p:
                yield pressure, drift, span, merged

    def exact(self, order, wide):
        trace = ea.canonicalize_ssa(ea.SSAProgram([self.ops[i] for i in order], self.pg.outputs))
        peak = ea.extract_liveness_and_cliques(trace)[-1]
        tiers = (peak+2)//2 if wide else 7
        ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, max(8,tiers)+1))
        placement, cost, exact = ea.solve_tier_exact(trace,max_tier=tiers,time_limit=2 if wide else .6)
        if exact and placement:
            ir = ea.emit_ir_from_ssa(trace, placement)
            assert ea.verify_and_score_ir(ir) == cost
            return cost, ir, tiers
        return None, None, tiers

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--anchor',type=Path,default=WORK/'control.ir')
    ap.add_argument('--label',default='pilot')
    ap.add_argument('--limit',type=int,default=40)
    ap.add_argument('--samples',type=int,default=1)
    ap.add_argument('--size',type=int,default=4)
    ap.add_argument('--radius',type=int,default=10)
    ap.add_argument('--beam',type=int,default=2)
    ap.add_argument('--seed',type=int,default=352)
    ap.add_argument('--pins',default='1,2')
    ap.add_argument('--targets',type=int,default=0)
    ap.add_argument('--wide',action='store_true')
    args = ap.parse_args()
    rng = random.Random(args.seed)
    trace = Trace(args.anchor.read_text())
    targets = sorted(trace.targets,key=lambda pq:pq[0]-pq[1])
    counts = Counter()
    pool = {}
    for p,q in targets[:args.targets or None]:
        for endpoint,other,direction in [(p,q,1),(q,p,-1)]:
            for region in trace.regions(endpoint,other,rng,args.samples,args.size,args.radius):
                weights = [rng.randint(2,5) for _ in trace.tier_masks] if args.samples>1 else [3]*8
                for shift in map(int,args.pins.split(',')):
                    cut = endpoint+shift if direction>0 else endpoint-shift+1
                    boundary = trace.boundary_at(region,cut)
                    if not (1 <= boundary.bit_count() <= 4):
                        continue
                    counts['cuts'] += 1
                    for pressure,drift,span,order in trace.shuffles(region,endpoint,other,cut,args.beam,args.radius,weights):
                        # Actual side-crossing gates must contain a dependency edge.
                        before = set(order[:cut])
                        crossed = {i for i in members(region) if (i<cut) != (i in before)}
                        closure = {endpoint}
                        while True:
                            new = closure | {i for i in crossed if trace.neighbors[i] & mask(closure)}
                            if new == closure:
                                break
                            closure = new
                        if len(crossed)<2 or closure != crossed:
                            continue
                        gain = q-p-span
                        detail = dict(region=list(members(region)),crossed=sorted(crossed),
                                      target=[p,q],tag=trace.sem[trace.ops[p].dest],
                                      separator=list(members(boundary)),cut=cut,span=span,gain=gain)
                        rank = (pressure / (sum(weights)/len(weights)), -gain,drift,rng.random())
                        if order not in pool or rank < pool[order][0]:
                            pool[order] = rank,detail
    print('generated',len(pool),dict(counts),flush=True)
    best = (math.inf,0)
    scores = Counter()
    for i,(order,(_,detail)) in enumerate(sorted(pool.items(),key=lambda item:item[1][0])[:args.limit]):
        cost, ir, tiers = trace.exact(order,args.wide)
        scores[cost] += 1
        if cost is not None and (cost,-detail['gain']) < best:
            best = cost,-detail['gain']
            detail.update(score=cost,order=order,tiers=tiers)
            (WORK/f'{args.label}.ir').write_text(ir)
            (WORK/f'{args.label}.json').write_text(json.dumps(detail,indent=2)+'\n')
            print('best',i,{k:v for k,v in detail.items() if k!='order'},flush=True)
        if (i+1)%50==0:
            print('progress',i+1,dict(scores),flush=True)
    print('scores',dict(scores),flush=True)

if __name__ == '__main__':
    main()

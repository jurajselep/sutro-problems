"""Probe coupled contraction-block and copy-route changes after coalescing."""
from collections import Counter, defaultdict
import argparse
import hashlib
import random
import time

import numpy as np

from coalesce import HERE, ea, graph, valid, check
from exchange import CutPrices, SCALE


class Search:
    def __init__(self, p, ad, label):
        self.p = p
        self.n = 32 + len(p.ops)
        self.roots, self.users = graph(p)
        self.sem = ea.decompile_semantics(p)
        self.original = list(range(32,self.n))
        self.inputs = (3,7,11,15,28,29,30,31)
        self.versions = defaultdict(list)
        for v in range(self.n):
            if self.roots[v] in self.inputs:
                self.versions[self.roots[v]].append(v)
        self.rewritable = [(op.dest,j) for op in p.ops for j,s in enumerate(op.srcs)
                           if self.roots[s] in self.inputs and op.dest >= 111 and
                           len(self.versions[self.roots[s]])>1]
        self.copies = [v for vs in self.versions.values() for v in vs if v>=32]
        self.sources = {o.dest:o.srcs for o in p.ops}
        self.groups = defaultdict(list)
        for o in p.ops:
            sem = self.sem[o.dest]
            if o.dest >= 110 and sem[0] == 'C':
                self.groups[sem[1]].append(o.dest)
        self.groups = list(self.groups.values())
        self.prices = CutPrices(p,ad)
        prefix = self.prices.prefixes[0]
        baseline = self.prices.priced_values[0]
        self.rhs = int(baseline.sum()-self.prices.offsets[0])
        self.prefix = prefix
        self.label = label
        self.original_bound = int(self.prices.offsets[0])

    def variant(self, rng):
        order = self.original[:]
        source = self.sources.copy()
        style = rng.randrange(5)
        if style == 0:
            block_a,block_b = rng.sample(self.groups,2)
            # Exchange ready contraction fragments and their pending reductions.
            # The dependency gate below handles copy readiness and partial products.
            keep = [v for v in order if v not in block_a and v not in block_b]
            a = sum(v < block_a[0] for v in keep)
            b = sum(v < block_b[0] for v in keep)
            if a > b:
                a,b,block_a,block_b = b,a,block_b,block_a
            order = keep[:a]+block_b+keep[a:b]+block_a+keep[b:]
        elif style in (1,2,4):
            for _ in range(1+(style == 2)):
                whole = rng.choice(self.groups)
                block = whole if rng.random()<.76 else whole[:rng.randrange(1,len(whole)+1)]
                pos = order.index(block[0])
                keep = [v for v in order if v not in block]
                gap = max(70,min(len(keep),pos+rng.randint(-14,14)))
                order = keep[:gap]+block+keep[gap:]
        if style != 1 or rng.random()<.45:
            for v,j in rng.sample(self.rewritable,rng.choices((1,2,3,4),(6,3,2,1))[0]):
                prev = source[v][j]
                available = [s for s in self.versions[self.roots[prev]]
                             if s != v and (s<32 or order.index(s)<order.index(v))]
                if available:
                    new = rng.choice(available)
                    row = list(source[v])
                    row[j] = new
                    source[v] = tuple(row)
        for _ in range(rng.choices((0,1,2),(5,7,2))[0]):
            v = rng.choice(self.copies)
            pos = order.index(v)
            order.pop(pos)
            gap = max(70,min(len(order),pos+rng.randint(-9,9)))
            order.insert(gap,v)
        return order, source

    def bound(self, order, sources):
        b = [0]*self.n
        e = [0]*self.n
        r = [0]*self.n
        birth = {v:idx for idx,v in enumerate(order,1)}
        for idx,v in enumerate(order,1):
            b[v] = idx
            for s in sources[v]:
                if s>=32 and birth[s] >= idx:
                    return
                e[s] = idx
                r[s] += 1
        for v in self.p.outputs:
            e[v] = len(order)+1
            r[v] += 1
        if min(r)==0:
            return
        price = self.prefix[e]-self.prefix[b]
        val = (price+SCALE*np.asarray(r)[:,None]*self.prices.tiers).min(axis=1)
        return int(val.sum()-self.rhs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seeds',nargs='+')
    ap.add_argument('--seconds',type=int,default=165)
    cfg=ap.parse_args()
    rng=random.Random(119)
    seen=set()
    counts=Counter()
    all_seeds=[]
    deadline=time.monotonic()+cfg.seconds
    for name in cfg.seeds:
        p,ad=ea.parse_ir_to_ssa((HERE/name).read_text())
        s=Search(p,ad,name)
        assert s.bound(s.original,s.sources)==s.original_bound
        all_seeds.append(s)
    count=0
    while time.monotonic()<deadline:
        s=all_seeds[count%len(all_seeds)]
        count+=1
        order,src=s.variant(rng)
        lb=s.bound(order,src)
        if lb is None:
            counts['dependency or dead-write excluded'] += 1
            continue
        key=tuple((s.p.ops[v-32].code,src[v]) for v in order),tuple(order),s.p.outputs
        sig=hashlib.blake2b(repr(key).encode(),digest_size=12).digest()
        if sig in seen:
            counts['duplicate']+=1
            continue
        seen.add(sig)
        if lb > 664*SCALE:
            counts['integer dual cutoff']+=1
            continue
        ops=[ea.SSAOp(s.p.ops[v-32].code,v,src[v]) for v in order]
        p=valid(ops,s.p.outputs)
        assert p
        score,ir,exact=check(p,665)
        counts['exact' if exact else 'bound/status',score,bool(ir)]+=1
        if ir:
            (HERE/'pack_gain.ir').write_text(ir)
            print('witness',s.label,score,lb/SCALE, order, src, flush=True)
            break
        if count%5000==0:
            print('status',count,dict(counts),flush=True)
    print('final',count,dict(counts),flush=True)


if __name__=='__main__':
    main()

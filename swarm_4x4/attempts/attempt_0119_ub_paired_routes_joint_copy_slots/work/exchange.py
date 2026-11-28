"""Price competitor captures across a merged replica's released tier-one window."""
import argparse
from collections import Counter
from itertools import combinations
import hashlib
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from coalesce import HERE, ea, graph, valid, check


SCALE = 1 << 18


class CutPrices:
    def __init__(self, p, ad, tiers=8):
        self.n, self.birth, self.end, self.reads, _, _ = ea.extract_liveness_and_cliques(p)
        self.last = len(p.ops)
        self.tiers = np.arange(1, tiers+1, dtype=np.int64)
        self.caps = 2*self.tiers - 1
        cut, val = np.nonzero((np.arange(self.last+1)[:,None] >= self.birth) &
                              (np.arange(self.last+1)[:,None] < self.end))
        cols = (val[:,None]*tiers + self.tiers-1).ravel()
        rows = (cut[:,None]*tiers + self.tiers-1).ravel()
        inequalities = coo_matrix((np.ones(len(cols)), (rows, cols)),
                                  shape=((self.last+1)*tiers, self.n*tiers)).tocsc()
        equalities = coo_matrix((np.ones(self.n*tiers),
                                (np.repeat(np.arange(self.n), tiers),np.arange(self.n*tiers))),
                                shape=(self.n,self.n*tiers)).tocsc()
        obj = (np.asarray(self.reads)[:,None]*self.tiers).ravel()
        rhs = np.tile(self.caps, self.last+1)
        self.prefixes = []
        self.offsets = []
        self.priced_values = []
        rng = np.random.default_rng(119)
        for noise in (0, .03, .1, .2):
            sol = linprog(obj+rng.uniform(-noise,noise,len(obj)), A_ub=inequalities,
                          b_ub=rhs, A_eq=equalities, b_eq=np.ones(self.n), method='highs')
            assert sol.success
            prices = np.rint(np.maximum(-sol.ineqlin.marginals,0)*SCALE).astype(np.int64)
            prefix = np.concatenate((np.zeros((1,tiers),dtype=np.int64),
                                     prices.reshape(self.last+1,tiers).cumsum(axis=0)))
            value = (prefix[self.end]-prefix[self.birth]+
                     (np.asarray(self.reads)*SCALE)[:,None]*self.tiers).min(axis=1)
            self.prefixes.append(prefix)
            self.offsets.append(int(value.sum()-prices @ rhs))
            self.priced_values.append(value)
        assert max(self.offsets) <= ea.verify_and_score_ir(ea.emit_ir_from_ssa(p,ad))*SCALE

    def additions(self, p, window):
        roots, use_map = graph(p)
        low, high = window
        total = 0
        survivors = []
        for v in range(self.n):
            uses = use_map[v]
            if not uses:
                continue
            birth = self.birth[v]
            if birth >= high or self.end[v] <= low:
                continue
            eligible = [u for u in uses if u[0] < self.n and u[0]-31 >= low]
            for k in range(1,len(eligible)+1):
                for subset in combinations(eligible,k):
                    first = min(u[0]-32 for u in subset)
                    end = max(u[0]-31 for u in subset)
                    start = max(birth, low-12)
                    stop = min(first,high-1)
                    if stop < start:
                        continue
                    old_end = max((u[0]-31 for u in set(uses)-set(subset)), default=birth)
                    gaps = np.arange(start,stop+1)
                    bounds = np.full(len(gaps), -10**12, dtype=np.int64)
                    for prefix, offset, baseline in zip(self.prefixes, self.offsets, self.priced_values):
                        for before in (0,1):
                            cut = gaps+before
                            source = (prefix[np.maximum(cut,old_end)]-prefix[birth] +
                                      SCALE*(self.reads[v]-k+1)*self.tiers)
                            new = prefix[end]-prefix[cut]+SCALE*k*self.tiers
                            bound = offset - baseline[v] + source.min(axis=1) + new.min(axis=1)
                            np.maximum(bounds,bound,out=bounds)
                    total += len(gaps)
                    survivors.extend((int(bounds[i]),v,int(gaps[i]),subset)
                                     for i in np.flatnonzero(bounds<=665*SCALE))
        return total,sorted(survivors)

    def retimings(self, p, window):
        _, use_map = graph(p)
        low, high = window
        for k, op in enumerate(p.ops):
            if op.code != 'copy' or self.end[op.dest] <= low or k >= high:
                continue
            earliest = self.birth[op.srcs[0]]
            latest = min(u[0]-32 for u in use_map[op.dest])
            for dst in range(max(earliest,low-8),min(high,latest)+1):
                if dst not in (k,k+1):
                    yield k,dst


def insert(p,v,gap,consumers):
    new = 32 + len(p.ops)
    consumers = set(consumers)
    ops = []
    for idx, op in enumerate(p.ops):
        if idx == gap:
            ops.append(ea.SSAOp('copy',new,(v,)))
        sources = tuple(new if (op.dest,j) in consumers else src for j,src in enumerate(op.srcs))
        ops.append(ea.SSAOp(op.code,op.dest,sources))
    return valid(ops,p.outputs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('paths',nargs='+')
    ap.add_argument('--seconds',type=float,default=165)
    cfg = ap.parse_args()
    start = time.monotonic()
    counts = Counter()
    seen = set()

    def probe(p, description):
        if p is None:
            counts['invalid'] += 1
            return
        key = tuple(p.ops),p.outputs
        if key in seen:
            counts['duplicate'] += 1
            return
        seen.add(key)
        score, ir, exact = check(p, 666)
        counts['exact' if exact else 'bound/status',score,bool(ir)] += 1
        if ir:
            sig = hashlib.sha256(ir.encode()).hexdigest()[:10]
            print('witness', path.name, score, description, sig, flush=True)
            (HERE/f'exchange_{score}_{sig}.ir').write_text(ir)
            return score < 665

    for filename in cfg.paths:
        path = HERE/filename
        p, ad = ea.parse_ir_to_ssa(path.read_text())
        roots, users = graph(p)
        prices = CutPrices(p,ad)
        # Both old capture bursts centered at these arithmetic positions.
        # Convert to actual IR gaps so intervening copies are all tested.
        copies = [op.dest for op in p.ops if op.code == 'copy' and roots[op.dest] in (7,11)]
        window = min(copies)-32-4,max(copies)-32+10
        total, survivors = prices.additions(p,window)
        counts['dual add excluded above 665'] += total-len(survivors)
        for bound,v,gap,subset in survivors:
            if time.monotonic()-start > cfg.seconds:
                break
            if probe(insert(p,v,gap,subset), ('insert',v,ea.decompile_semantics(p)[v],gap,subset,bound/SCALE)):
                return
        for k,gap in prices.retimings(p,window):
            if time.monotonic()-start > cfg.seconds:
                break
            ops = p.ops[:]
            op = ops.pop(k)
            ops.insert(gap-(gap>k),op)
            if probe(valid(ops,p.outputs),('retime',k,gap)):
                return
        print('summary',path.name,total,len(survivors),dict(counts),'elapsed',round(time.monotonic()-start,2),flush=True)
        if time.monotonic()-start > cfg.seconds:
            break

if __name__ == '__main__':
    main()

"""Test the saturated-cut inequality with the same contraction as the Lean proof."""
from pathlib import Path
from time import perf_counter
import sys
from matmul import score_4x4
from potential import rank, trace

def duals(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    assert len(pivots) >= 29
    basis = []
    for free in set(range(32)) - pivots.keys():
        v = 1 << free
        for j, row in sorted(pivots.items()):
            if (row & v).bit_count() % 2:
                v |= 1 << j
        basis += [v ^ u for u in [0] + basis]
    return basis

def critical(path):
    addresses, linear, quadratic, ops, outs = trace(path)
    live = set(outs)
    pure = []
    for t in range(len(ops) - 1, -1, -1):
        op, dst, src = ops[t]
        old = pure.copy()
        pure.extend(linear[v] for v in src if not quadratic[v])
        live.discard(dst)
        live.update(src)
        if rank(pure) == 32:
            break
    projections=[]
    for dual in duals(old):
        for u in range(32):
            if not ((dual >> u) & 1):
                continue
            coords = ([16 + 4*(u % 4)+j for j in range(4)] if u < 16 else
                      [4*i + ((u-16)//4) for i in range(4)])
            def project(v):
                return linear[v] | sum(
                    (((quadratic[v] >> (32*j)) & dual).bit_count() % 2) << (32+k)
                    for k,j in enumerate(coords))
            projections.append((project, [project(dst)] if op == 'mul' else []))
    rows=[]
    for s in [16,25]:
        high=lambda v: addresses[v]>s
        H=[v for v in live if high(v)]
        L=[v for v in live if not high(v)]
        suffixLive=set(outs)
        births=[0,0]
        repeats=0
        for kind,v,ss in reversed(ops[t:]):
            if v in suffixLive and high(v):
                births[kind!='mul'] += 1
            suffixLive.discard(v)
            repeats+=sum(map(high,ss))-len({a for a in ss if high(a) and a not in suffixLive})
            suffixLive.update(ss)
        pre=sum(high(a) for _,_,ss in ops[:t] for a in ss)
        total=sum(high(a) for _,_,ss in ops for a in ss)+sum(map(high,outs))
        assert total == pre + len(H) + sum(births) + repeats
        nullities=[]
        for project,seeds in projections:
            context=list(map(project,L))+seeds
            space=list(map(project,H))+context
            assert rank(space)==36
            nullities.append(len(H)+rank(context)-36)
        rows.append((s,total,pre,*births,repeats,min(nullities),max(nullities)))
    return t,len(live),len(projections),rows

if __name__=='__main__':
    start=perf_counter()
    paths=list(dict.fromkeys(map(Path,sys.argv[1:])))
    for path in paths:
        score=score_4x4(path.read_text())
        print(path,score,critical(path),flush=True)
    print('Elapsed',perf_counter()-start,'canonical full checks',len(paths))

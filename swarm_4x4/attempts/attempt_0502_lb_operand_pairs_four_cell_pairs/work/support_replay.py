"""Replay the old rank-four control and build a new witness with six supported branch units."""
from collections import defaultdict
import json
from pathlib import Path
import sys

work = Path(__file__).resolve().parent
sys.path.insert(0, str(work.parents[2].parent))
from matmul import matmul

def gf_mul(a, b):
    result = 0
    for _ in range(4):
        if b & 1:
            result ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return result

def dot(x, y):
    return (x & y).bit_count() & 1

output_tags = [
    sum(((gf_mul(1 << bit, 1 << j) >> i) & 1) << bit for bit in range(4))
    for i in range(4) for j in range(4)
]
star_tags = output_tags[:4]
supported = sys.argv[1:] == ["--support-full"]
assert supported or sys.argv[1:] == ["--rank-four"]
name = "support_full_witness" if supported else "span_rank_four_witness"
lean_name = "SupportFullWitness" if supported else "SpanRankFourWitness"
near = set(range(1, 16))
outputs = list(range(33,49))
ops = []

def emit(op, dst, left, right):
    ops.append((op,dst,left,right))

def cancel(a,b,tag):
    emit('mul',50,a,b)
    emit('mul',51,a,b)
    out = outputs[star_tags.index(tag)]
    emit('add',out,out,50)
    emit('sub',out,out,51)

emit('add',49,1,2)  # X = A00 + A01
for i in range(4):
    for j in range(4):
        out = outputs[4*i+j]
        for k in range(4):
            a,b = 1+4*i+k,17+4*k+j
            dst = out if k == 0 else 50
            if not supported and (i,k) == (0,0) and j < 2:
                emit('mul',51,49,b)
                emit('mul',50,2,b)
                emit('sub',out,51,50)
            else:
                emit('mul',dst,a,b)
            if k:
                emit('add',out,out,dst)

# Put the four new star partners entirely in k=2, disjoint from the
# two k-layers used in X. The control uses the earlier k=0/1 construction.
edges = list(enumerate(range(25, 29))) if supported else [(2, 23), (3, 24)]
for j, neighbor in edges:
    emit('mul',50,49,neighbor)
    emit('add',outputs[j],outputs[j],50)
    emit('mul',50,1,neighbor)
    emit('sub',outputs[j],outputs[j],50)
    emit('mul',50,2,neighbor)
    emit('sub',outputs[j],outputs[j],50)

if not supported:
    for tag in star_tags[:2]:
        cancel(1,18,tag)

def csv(seq):
    return ','.join(map(str,seq))

ir = '\n'.join([csv(range(1,33)), *(f'{op} {csv(args)}' for op,*args in ops), csv(outputs)])+'\n'
score = matmul.score_4x4(ir)
(work/f'{name}.ir').write_text(ir)

# Versioned nodes carry a binary linear form and binary alternating polynomial.
memory = {k:k-1 for k in range(1,33)}
nodes = [(1 << i, frozenset(), (), None) for i in range(32)]
for op,d,a,b in ops:
    x,y = memory[a],memory[b]
    la,qa,_,_ = nodes[x]
    lb,qb,_,_ = nodes[y]
    if op == 'mul':
        assert not qa and not qb
        terms = frozenset((i,j) for i in range(32) for j in range(i+1,32)
                          if (((la >> i) & (lb >> j)) ^ ((la >> j) & (lb >> i))) & 1)
        node = (0,terms,(),(la,lb))
    else:
        node = (la ^ lb,qa ^ qb,(x,y),None)
    memory[d] = len(nodes)
    nodes.append(node)

live = set(memory[out] for out in outputs)
tags = defaultdict(int)
for out,tag in zip(outputs,output_tags):
    tags[memory[out]] ^= tag
rows = []
for i in range(len(nodes)-1,31,-1):
    _,q,args,edge = nodes[i]
    if i not in live or not q:
        continue
    if edge:
        rows.append((*edge,tags[i],q))
    else:
        for arg in args:
            if nodes[arg][1]:
                live.add(arg)
                tags[arg] ^= tags[i]

def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)

def unique_nonzero_null(rows, width):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    free, = set(range(width)) - pivots.keys()
    result = 1 << free
    for pivot, row in sorted(pivots.items()):
        if dot(row, result):
            result |= 1 << pivot
    assert all(not dot(row, result) for row in rows)
    return result


def components(adjacency, vertices):
    remaining = set(vertices)
    while remaining:
        component = {min(remaining)}
        while (expanded := component.union(*(adjacency[a] for a in component))) != component:
            component = expanded
        remaining -= component
        yield component


def component_rank(component, adjacency):
    positions = {a: i for i, a in enumerate(sorted(component))}
    return rank(sum(1 << positions[b] for b in adjacency[a]) for a in component)


def inverse_rows(pairs):
    rows = [1 << (32+i) for i in range(32)]
    for a, b in pairs:
        rows[a] ^= 1 << b
        rows[b] ^= 1 << a
    for column in range(32):
        pivot = next(i for i in range(column, 32) if rows[i] >> column & 1)
        rows[column], rows[pivot] = rows[pivot], rows[column]
        for i in range(32):
            if i != column and rows[i] >> column & 1:
                rows[i] ^= rows[column]
    return [row >> 32 for row in rows]


def inverse_pairing(leaf, neighbor, inverse):
    image = 0
    for i, row in enumerate(inverse):
        if leaf >> i & 1:
            image ^= row
    return dot(image, neighbor)


support_excess = 0
results = {}
for f in range(1,16):
    parity = set()
    adjacency = defaultdict(set)
    counts = defaultdict(int)
    for a,b,t,q in rows:
        if not dot(f,t):
            continue
        counts[a] += 1
        counts[b] += 1
        parity.symmetric_difference_update(q)
        adjacency[a].symmetric_difference_update({b})
        adjacency[b].symmetric_difference_update({a})
    target = {(4*i+k,16+4*k+j) for i in range(4) for j in range(4) for k in range(4)
              if dot(f,output_tags[4*i+j])}
    assert parity == target
    results[f] = {'active':len(counts), 'x_degree':counts[3]}
    if f in near:
        physical_components = [(c, component_rank(c, adjacency))
                               for c in components(adjacency, counts)]
        singular, = [c for c, r in physical_components if r < len(c)]
        assert component_rank(singular, adjacency) + 1 == len(singular)
        component, r = next((c, r) for c, r in physical_components if 3 in c)
        inverse = inverse_rows(target)
        failed = {a for a in counts if counts[a] == 1 and
                  not inverse_pairing(a, next(iter(adjacency[a])), inverse)}
        assert failed <= singular
        ordered = sorted(singular)
        codes = [sum(1 << ordered.index(b) for b in adjacency[a]) for a in ordered]
        null = unique_nonzero_null(codes, len(ordered))
        support = {a for i, a in enumerate(ordered) if null >> i & 1}
        assert failed <= support
        if supported:
            assert failed == ({3} if counts[3] == 1 else set())
        assert all(next(iter(adjacency[a])) not in support for a in counts if counts[a] == 1)
        paired = defaultdict(set)
        paired_degree = defaultdict(int)
        for a in counts:
            support_neighbors = sorted(adjacency[a] & support)
            assert len(support_neighbors) % 2 == 0
            for b, c in zip(support_neighbors[::2], support_neighbors[1::2]):
                paired[b].add(c)
                paired[c].add(b)
                paired_degree[b] += 1
                paired_degree[c] += 1
        assert list(components(paired, support)) == [support]
        assert all(paired_degree[a] == len(adjacency[a]) for a in support)
        results[f]["x_in_kernel_support"] = 3 in support
        support_excess += max(0, counts[3]-2) if 3 in support else 0
        assert len(failed) <= 2 + sum(max(len(adjacency[a])-2, 0) for a in support)
        assert len(failed) <= 2 + sum(max(len(adjacency[a])-2, 0) for a in singular)
        results[f].update(component=len(component), component_rank=r, failed_leaves=len(failed))
        if counts[3] >= 3:
            assert component == singular and counts[3] == len(adjacency[3])

actual_tags = [t for a,b,t,_ in rows if 3 in (a,b)]
assert sorted(actual_tags) == sorted(star_tags) and rank(actual_tags) == 4
assert {f for f,r in results.items() if r['active'] == 33} == near
assert sum(max(0,results[f]['x_degree']-2) for f in near) == 6
assert rank(near) == 4
assert support_excess == (6 if supported else 0)
result = dict(support_excess=support_excess, score=score, products=len(rows), tags=actual_tags, near=sorted(near), characters=results)
(work/f'{name}.json').write_text(json.dumps(result,indent=2)+'\n')
print(f"{name}: {score=}, products={len(rows)}, supported branch units={support_excess}, "
      f"failed leaves={sum(r['failed_leaves'] for r in results.values())}")

lean_ops = ',\n    '.join(f'.{op} {d} {a} {b}' for op,d,a,b in ops)
(work/f'{lean_name}.lean').write_text(f'''import Matmul4x4.Locked.Spec
open Matmul4x4.Spec

def spanProgram : Program := {{
  inputs := {list(range(1,33))}
  ops := [
    {lean_ops}]
  outputs := {outputs}
}}

set_option maxRecDepth 200000 in
theorem spanScore : scoreMatmul 4 spanProgram = some {score} := rfl

set_option maxRecDepth 200000 in
theorem spanCost : spanProgram.cost = {score} := rfl

theorem spanValid : ValidMatmul4x4 spanProgram := by
  unfold ValidMatmul4x4
  rw [spanScore, spanCost]

#print axioms spanValid
''')

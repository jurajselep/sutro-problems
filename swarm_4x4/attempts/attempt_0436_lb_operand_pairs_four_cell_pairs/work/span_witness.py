"""Build and replay a valid program attaining the rank-three near-span branch cap."""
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
# The first and fourth local selection bits agree on this hyperplane.
# Both degree-three selectors therefore keep the fourth edge of X.
rank_four = sys.argv[1:] == ["--rank-four"]
include_full = sys.argv[1:] != ["--omit-full"]
if rank_four:
    hyperplane_tag = 0
    expected_excess = 6
elif include_full:
    hyperplane_tag = star_tags[0] ^ star_tags[3]
    expected_excess = 4
else:
    # Odd weight excludes the all-four selector but retains three triples.
    hyperplane_tag = star_tags[0] ^ star_tags[1] ^ star_tags[2]
    expected_excess = 3
name = "span_witness" if include_full else "span_no_full_witness"
lean_name = "SpanWitness" if include_full else "SpanNoFullWitness"
if rank_four:
    name = "span_rank_four_witness"
    lean_name = "SpanRankFourWitness"
near = {f for f in range(1, 16) if not dot(f, hyperplane_tag)}
assert len(near) == (15 if rank_four else 7)
outputs = list(range(33,49))
ops = []

def emit(op, dst, left, right):
    ops.append((op,dst,left,right))

def cancel(a,b,tag):
    emit('mul',50,a,b)
    emit('mul',51,a,b)
    j = star_tags.index(tag) if tag in star_tags else None
    for i, out in enumerate(outputs[:4]):
        if i == j or j is None and dot(dual[i],tag):
            emit('add',out,out,50)
            emit('sub',out,out,51)

dual = [next(f for f in range(1,16) if [dot(f,t) for t in star_tags] ==
             [int(i == j) for j in range(4)]) for i in range(4)]
emit('add',49,1,2)  # X = A00 + A01
for i in range(4):
    for j in range(4):
        out = outputs[4*i+j]
        for k in range(4):
            a,b = 1+4*i+k,17+4*k+j
            dst = out if k == 0 else 50
            if (i,k) == (0,0) and j < (2 if rank_four else 3):
                emit('mul',51,49,b)
                emit('mul',50,2,b)
                emit('sub',out,51,50)
            else:
                emit('mul',dst,a,b)
            if k:
                emit('add',out,out,dst)

# Finish the four distinct X tags with zero corrections using neighbors in
# the second k-layer. In the rank-four example two tags retain an original
# A00 product, so every branching selection keeps at least one such product.
for j, neighbor in ([(2, 23), (3, 24)] if rank_four else [(3, 21)]):
    emit('mul',50,49,neighbor)
    emit('add',outputs[j],outputs[j],50)
    emit('mul',50,1,neighbor)
    emit('sub',outputs[j],outputs[j],50)
    emit('mul',50,2,neighbor)
    emit('sub',outputs[j],outputs[j],50)

# Restore visibility of A00 in the common cover without more X incidences.
for tag in star_tags[:(2 if rank_four else 3)]:
    cancel(1,18,tag)
if hyperplane_tag:
    # A new direction is active precisely off the near hyperplane.
    emit('add',52,3,4)
    cancel(52,18,hyperplane_tag)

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
        assert len(failed) <= 2 + sum(max(len(adjacency[a])-2, 0) for a in singular)
        results[f].update(component=len(component), component_rank=r, failed_leaves=len(failed))
        if counts[3] >= 3:
            assert component == singular and counts[3] == len(adjacency[3])

actual_tags = [t for a,b,t,_ in rows if 3 in (a,b)]
assert sorted(actual_tags) == sorted(star_tags) and rank(actual_tags) == 4
assert {f for f,r in results.items() if r['active'] == 33} == near
assert sum(max(0,results[f]['x_degree']-2) for f in near) == expected_excess
assert rank(near) == (4 if rank_four else 3)
result = dict(score=score, products=len(rows), tags=actual_tags, near=sorted(near), characters=results)
(work/f'{name}.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))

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

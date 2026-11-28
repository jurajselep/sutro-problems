"""Construct a valid program where the two actual 33-vertex characters both hit one deficient star."""
import json
from functools import reduce
from operator import xor
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(WORK.parents[2].parent))
from matmul import matmul

def gf_mul(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return result

def dot(a, b):
    return (a & b).bit_count() % 2

output_tags = [
    sum(((gf_mul(1 << bit, 1 << j) >> i) & 1) << bit for bit in range(4))
    for i in range(4) for j in range(4)
]
u, v, t = output_tags[:3]
double_hits = [f for f in range(1, 16) if all(dot(f, tag) for tag in (t,u,v))]
assert len(double_hits) == 2
annihilators = [tag for tag in range(1, 16) if all(not dot(f,tag) for f in double_hits)]
assert len(annihilators) == 3

ops = []
outputs = list(range(33, 49))
def emit(op, dst, left, right):
    ops.append((op,[dst,left,right]))

emit('add', 49, 1, 2)
for i in range(4):
    for j in range(4):
        out = outputs[4*i+j]
        for k in range(4):
            a = 1+4*i+k
            b = 17+4*k+j
            dst = out if k == 0 else 50
            if (i,k) == (0,0) and j < 2:
                emit('mul', 51, 49, b)
                emit('mul', 50, 2, b)
                emit('sub', out, 51, 50)
            else:
                emit('mul', dst, a, b)
            if k:
                emit('add', out, out, dst)

# x*A0 + x*A1 - x*x vanishes over the integers. The square has zero
# alternating mod-two part, so the first two multiplications are the only
# additional exact product rows. Their partners are distinct existing vertices.
emit('mul', 50, 49, 1)
emit('add', outputs[2], outputs[2], 50)
emit('mul', 50, 49, 2)
emit('add', outputs[2], outputs[2], 50)
emit('mul', 50, 49, 49)
emit('sub', outputs[2], outputs[2], 50)

# Add two active directions outside the span of the two target characters.
emit('add', 52, 3, 4)
emit('add', 53, 19, 20)
for tag in annihilators[:2]:
    support = next(mask for mask in range(1,16) if
                   reduce(xor,
                      [output_tags[j] for j in range(4) if mask >> j & 1],0) == tag)
    emit('mul', 50, 52, 53)
    emit('mul', 51, 52, 53)
    for j in range(4):
        if support >> j & 1:
            emit('add', outputs[j], outputs[j], 50)
            emit('sub', outputs[j], outputs[j], 51)

def csv(xs):
    return ','.join(map(str,xs))

ir = '\n'.join([csv(range(1,33)), *(f'{op} {csv(args)}' for op,args in ops), csv(outputs)])+'\n'
score = matmul.score_4x4(ir)
(WORK/'rank_three_counterexample.ir').write_text(ir)

# Track actual mod-two quadratic values and formal product-ID coefficients.
# The quadratic-value check reproduces the exact collector's liveness pruning.
memory = {a: (1 << (a-1), frozenset(), 0) for a in range(1,33)}
products = []
trace = []
for op,(d,a,b) in ops:
    va,vb = memory[a],memory[b]
    (la,qa,pa),(lb,qb,pb) = va,vb
    if op == 'mul':
        assert not (qa or qb or pa or pb)
        parity = set()
        for i in range(32):
            for j in range(32):
                if i != j and la >> i & lb >> j & 1:
                    parity.symmetric_difference_update({(min(i,j),max(i,j))})
        index = len(products)
        products.append((la,lb))
        memory[d] = (0, frozenset(parity), 1 << index)
    else:
        index = None
        memory[d] = (la ^ lb, qa ^ qb, pa ^ pb)
    trace.append((op,d,a,b,index,va,vb,memory[d]))

live = set(outputs)
essential = set()
for op,d,a,b,index,va,vb,vd in reversed(trace):
    if d not in live:
        continue
    live.remove(d)
    if op == 'mul':
        if vd[1]:
            essential.add(index)
    elif vd[1]:
        live.update(addr for addr,value in [(a,va),(b,vb)] if value[1])

tags = [0] * len(products)
for out,tag in zip(outputs,output_tags):
    _,_,provenance = memory[out]
    for i in range(len(products)):
        if provenance >> i & 1:
            tags[i] ^= tag
omitted = set(range(len(products))) - essential
assert len(omitted) == 1 and products[next(iter(omitted))] == (3,3)
rows = [(a,b,tag) for i,((a,b),tag) in enumerate(zip(products,tags)) if i in essential]
at_new = [tag for a,b,tag in rows if a == 3 or b == 3]
assert sorted(at_new) == sorted([u,v,t,t])
active_counts = {}
degrees = {}
for f in range(1,16):
    selected = [(a,b) for a,b,tag in rows if dot(f,tag)]
    active_counts[f] = len({x for row in selected for x in row})
    parity = set()
    for a,b in selected:
        for i in range(32):
            for j in range(32):
                if i != j and a >> i & b >> j & 1:
                    parity.symmetric_difference_update({(min(i,j),max(i,j))})
    expected = {(4*i+k,16+4*k+j) for i in range(4) for j in range(4) for k in range(4)
                if dot(f,output_tags[4*i+j])}
    assert parity == expected
    degrees[f] = sum((a == 3) + (b == 3) for a,b in selected)
near = [f for f in active_counts if active_counts[f] == 33]
neighbors = {b if a == 3 else a for a,b,_ in rows if a==3 or b==3}
assert len(neighbors) == 4
def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            pivot = x.bit_length()
            if pivot not in pivots:
                pivots[pivot] = x
                break
            x ^= pivots[pivot]
    return len(pivots)

components = {}
for f in near:
    edges = [(a,b) for a,b,tag in rows if dot(f,tag)]
    adjacency = {a:set() for edge in edges for a in edge}
    for a,b in edges:
        adjacency[a].symmetric_difference_update({b})
        adjacency[b].symmetric_difference_update({a})
    assert adjacency[3] == neighbors
    component = {3}
    while True:
        expanded = component.union(*(adjacency[a] for a in component))
        if expanded == component:
            break
        component = expanded
    positions = {a:i for i,a in enumerate(sorted(component))}
    matrix = [sum(1 << positions[b] for b in adjacency[a]) for a in component]
    component_rank = rank(matrix)
    assert component_rank == len(component)-1
    components[f] = {'vertices':len(component), 'rank':component_rank}

branch = sum(max(0,degrees[f]-2) for f in near)
assert near == double_hits and branch == 4 > len(near) + 1
data = {'score':score,'exact_live_products':len(rows),'degree_four_tags':at_new,
        'near':near,'distinct_partners':sorted(neighbors),'singular_components':components,'active_counts':active_counts,'selected_degrees':degrees,'branch':branch}
(WORK/'physical_counterexample.json').write_text(json.dumps(data,indent=2)+'\n')
print(data)

lean_ops = ',\n    '.join(f'.{op} '+ ' '.join(map(str,args)) for op,args in ops)
(WORK/'Counterexample.lean').write_text(f'''import Matmul4x4.Locked.Spec

open Matmul4x4.Spec

def deficientProgram : Program := {{
  inputs := {list(range(1,33))}
  ops := [
    {lean_ops}]
  outputs := {outputs}
}}

set_option maxRecDepth 200000 in
theorem deficientScore : scoreMatmul 4 deficientProgram = some {score} := rfl

set_option maxRecDepth 200000 in
theorem deficientCost : deficientProgram.cost = {score} := rfl

theorem deficientValid : ValidMatmul4x4 deficientProgram := by
  unfold ValidMatmul4x4
  rw [deficientScore, deficientCost]

#print axioms deficientValid
''')
